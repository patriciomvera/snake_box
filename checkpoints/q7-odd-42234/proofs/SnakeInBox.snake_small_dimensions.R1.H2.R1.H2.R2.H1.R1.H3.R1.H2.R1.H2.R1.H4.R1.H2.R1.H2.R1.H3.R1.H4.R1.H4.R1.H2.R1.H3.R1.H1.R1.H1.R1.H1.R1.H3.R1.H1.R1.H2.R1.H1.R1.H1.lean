import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 30239724199971) (lf 12483338298) (lf 30239724199971) (lf 30239724199971)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 98531217821735768159698950) (lf 9371954918371161194654)) (node (node (lf 84023517546408279781031942) (lf 3506487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608667668) (lf 12886376500) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 6912794663)) (node (node (lf 6375596059) (lf 3309923) (lf 6375596059) (lf 6375596059)) (node (lf 12685107355) (lf 136353669906516) (lf 12685107355) (lf 12685107355)) (lf 990910679573102740) (lf 68726792429645))) (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 123709890977949)) (node (node (lf 270353) (lf 3522835) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 1786001) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 12986944727638820388896)) (node (node (lf 84628054252200188107210760) (lf 3195205) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437260579666835849238) (lf 117659958689846) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 843817)) (node (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 16913219708) (lf 106115557187765) (lf 106115557187765)) (lf 122609976533143) (lf 7449960551))) (node (node (node (lf 1122439) (lf 140203706269886) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 12080701492) (lf 97318121808009) (lf 97318121808009)) (lf 46734412128323) (lf 9298167940976811278492)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 12080021528) (lf 12819226795) (lf 12819226795)) (lf 58829040083011) (lf 9445746397716005126304)) (node (node (lf 120409073868947) (lf 3490127) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (lf 123709085573321) (lf 61030211084387)) (node (node (lf 6644097059) (lf 3219847) (lf 6644097059) (lf 6644097059)) (node (lf 9298023808194401697948) (lf 139653412798566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426882073) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 3162371) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 15033491552) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 140202833862875)) (node (node (lf 117108525670547) (lf 3260715) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499317) (lf 100066832859176) (lf 1499317) (lf 1499317)) (lf 6241755211) (lf 59930162520133)) (node (node (lf 12684861595) (lf 3178845) (lf 12684861595) (lf 12684861595)) (node (lf 864792845495992488) (lf 116561655005256) (lf 864792845495992488) (lf 864792845495992488)) (lf 51133264076821) (lf 130857723322570)) (node (node (lf 95119098552483) (lf 1105925) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 136903762043081) (lf 203417839222866)))) (node (node (node (node (lf 548871) (lf 1711436586065690684) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 13422862408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171361) (lf 53332555767885)) (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 12215001142) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 1843297)) (node (node (lf 819742003734659206) (lf 3391803) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058197) (lf 14631206964) (lf 12685058197) (lf 12685058197)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3457381) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 123159664394326) (lf 105015911211163) (lf 105015911211163)) (lf 52232641470535) (lf 130307900350637))) (node (node (node (lf 73733) (lf 1720444884832075838) (lf 73733) (lf 73733)) (node (lf 2751782921) (lf 16644087928) (lf 2751782921) (lf 2751782921)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 99135164195684672269221896) (lf 141302345490649)) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416639127) (lf 126456051843126) (lf 12416639127) (lf 12416639127)) (lf 14966972615) (lf 991333)) (node (node (lf 106113677910173) (lf 3473779) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021045) (lf 128657893703776) (lf 139100906021045) (lf 139100906021045)) (lf 999917878962077846) (lf 8523735143))) (node (node (node (lf 1122313) (lf 141304358969569) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 12483354682) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 1269907) (lf 3178789) (lf 1269907) (lf 1269907)) (node (lf 16040583343) (lf 13422362648) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119897) (lf 139650460008506) (lf 66524279119897) (lf 66524279119897)) (lf 1008921229322158224) (lf 59930564976683)) (node (node (lf 11476967587) (lf 3441021) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 138555109113976) (lf 34638576148527) (lf 34638576148527)) (lf 66526426865737) (lf 1144045712696983726))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 954848892909928580) (lf 3211569) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532087) (lf 116559507521576) (lf 1532087) (lf 1532087)) (lf 7315529805) (lf 7315693605)) (node (node (lf 14832378013) (lf 3277151) (lf 14832378013) (lf 14832378013)) (node (lf 34638710399019) (lf 125357748158536) (lf 34638710399019) (lf 34638710399019)) (lf 12544182333624451366932) (lf 130857655943338)) (node (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 136904298930377) (lf 17181909208)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 14362386518) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728417) (lf 68725987057693)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 1573009) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 53332690018385)) (node (node (lf 31338296188951) (lf 3277117) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163456660) (lf 128654940913716) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 130857387475110)) (node (node (lf 10671579287) (lf 3178857) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504365) (lf 136353804124246) (lf 33539064504365) (lf 33539064504365)) (lf 103366625961301253300994070) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 141304358887647) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 17046741118) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 1543675923) (lf 3408153) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 15704662122) (lf 4228243495) (lf 4228243495)) (lf 119310502109321) (lf 141302345474265)) (node (node (lf 102815008792731) (lf 3408201) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282290327) (lf 139650191573046) (lf 12282290327) (lf 12282290327)) (lf 1712209) (lf 8120999977)) (node (node (lf 1008894837821505680) (lf 3375481) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557138589) (lf 126459138850916) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603593) (lf 69826438324303))) (node (node (node (lf 756683911430455428) (lf 141304224751809) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 13422878792) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3211559) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 15033171992) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416439491) (lf 6913024067)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297269) (lf 1786048) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 109412288176133265261609002)) (node (node (lf 1400995) (lf 3359103) (lf 1400995) (lf 1400995)) (lf 69823216705567) (lf 53332287234073) (lf 909421))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 16644104312) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 3424565) (lf 47830433718291) (lf 47830433718291)) (node (lf 1532051) (lf 125355600674856) (lf 1532051) (lf 1532051)) (lf 14027432139) (lf 15839568068)) (node (node (lf 8117414157133615939732) (lf 3408225) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11585104751533025091626) (lf 138551887888456) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 121510599237781) (lf 7315742797)) (node (node (lf 125906229502117) (lf 1089560) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 1117015867454570696) (lf 140754200232120)))) (node (node (node (node (lf 1204359) (lf 140754468831452) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 15033475168) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545776) (lf 12839492374438441746460)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 14228267092) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 12986944728738600517712)) (node (node (lf 31338296188949) (lf 3350935) (lf 31338296188949) (lf 31338296188949)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (lf 100949364644900102929465414) (lf 6913040457)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860061) (lf 15302606948) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534) (lf 1135037413930401964))) (node (node (node (lf 73735) (lf 140754603065566) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 1105944) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 972888033719779464) (lf 141302345441441)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813353) (lf 117660227125306) (lf 31339772813353) (lf 31339772813353)) (lf 6510223437) (lf 598057)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 139653278580836) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769431) (lf 140203773485287))) (node (node (node (lf 630801) (lf 9482770506747171569856) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 14362402902) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 12913288357932668928030)) (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 16643981336) (lf 106114751766697) (lf 106114751766697)) (lf 1053955576194228418) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 106115288703145) (lf 15705047146) (lf 106115288703145) (lf 106115288703145)) (lf 1744981) (lf 109412288176132714901618730)) (node (node (lf 29140078370853) (lf 3473791) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 119311441764553) (lf 1657385143260282928))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 47832446984211) (lf 3359031) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387141674337476644) (lf 138549740404776) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432133) (lf 129757741613220)) (node (node (lf 4228128799) (lf 3162467) (lf 4228128799) (lf 4228128799)) (node (lf 12819341499) (lf 123159530176596) (lf 12819341499) (lf 12819341499)) (lf 990910679573102740) (lf 68726792478765)) (node (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 121510733373595) (lf 8389615675))))) (node (node (node (node (node (lf 286725) (lf 68727731888189) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 1572869) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744825) (lf 120960977551514)) (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 9371954918371161129118)) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090997) (lf 109963242962996) (lf 12685090997) (lf 12685090997)) (lf 15906611405) (lf 61029808365639)) (node (node (lf 4228112407) (lf 3375461) (lf 4228112407) (lf 4228112407)) (node (lf 103916399583387) (lf 138552693194836) (lf 103916399583387) (lf 103916399583387)) (lf 1761367) (lf 68726792429613))) (node (node (node (lf 1597603) (lf 69827243532351) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 15704342533) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 121510733455565)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 15033171985) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 123710025212121)) (node (node (lf 84628054252200188107194376) (lf 3227973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1396149973036613654) (lf 14631223350) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 13893198023) (lf 8121016393)) (node (node (lf 53328528777241) (lf 3359091) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187757) (lf 17047437438) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959238) (lf 8523735147))) (node (node (node (lf 1237127) (lf 141304359002361) (lf 1237127) (lf 1237127)) (node (lf 101716705222793) (lf 12214255623) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 9298154428528259072156)) (node (node (lf 1220755) (lf 3211553) (lf 1220755) (lf 1220755)) (node (lf 16040452267) (lf 12214255640) (lf 16040452267) (lf 16040452267)) (lf 58829174300739) (lf 9445746397715736690848)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136281) (lf 128655343566906) (lf 66524279136281) (lf 66524279136281)) (lf 123709085556937) (lf 61030211084331)) (node (node (lf 6644129827) (lf 3375485) (lf 6644129827) (lf 6644129827)) (node (lf 9298010295745849426076) (lf 136355146301546) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287332425) (lf 140203773452495))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 15301640199) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 117110136283283) (lf 3309867) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532085) (lf 102265856147496) (lf 1532085) (lf 1532085)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 1116998273120780468) (lf 117661166649416) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 51132995510293) (lf 130857723322538)) (node (node (lf 99517145063587) (lf 1089543) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372703) (lf 123709622493385) (lf 2039929)))) (node (node (node (node (lf 286739) (lf 1711436586065559612) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 14227767301) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197728441) (lf 68725987057749)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 12482723857) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486189767) (lf 53332690051161)) (node (node (lf 963857191810515078) (lf 3440955) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148056213) (lf 123157382692916) (lf 12148056213) (lf 12148056213)) (lf 6376005711) (lf 15973802182)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (node (lf 12550758555) (lf 125358687682646) (lf 12550758555) (lf 12550758555)) (lf 52232641470487) (lf 139104127639757))) (node (node (node (lf 172037) (lf 1720444884831944766) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 16912449541) (lf 3288670245) (lf 3288670245)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 15435874321) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 123710025179297)) (node (node (lf 1270031589472165906) (lf 3227975) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 105015777091751) (lf 128655075131446) (lf 105015777091751) (lf 105015777091751)) (lf 16040714439) (lf 827465)) (node (node (lf 123708011454623) (lf 3506547) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 136354475212896) (lf 139100906021037) (lf 139100906021037)) (lf 122060220711062) (lf 8523735119))) (node (node (node (lf 40134926082057) (lf 141304358969537) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 1572871) (lf 828755251310133384) (lf 828755251310133384)) (lf 97926090784102505085681668) (lf 69825498701911)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 14227767320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 66524279021593) (lf 13423345736) (lf 66524279021593) (lf 66524279021593)) (lf 1008921229187940496) (lf 61030076801099)) (node (node (lf 1351843) (lf 3473789) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 139654620758136) (lf 34638576148511) (lf 34638576148511)) (lf 48933972287513) (lf 1076488969238724782))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172896167501956) (lf 140202833862863)) (node (node (lf 954862087049461892) (lf 3244337) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499299) (lf 117659019165736) (lf 1499299) (lf 1499299)) (lf 6241755205) (lf 6778560549)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399003) (lf 126457259802696) (lf 34638710399003) (lf 34638710399003)) (lf 12544200348022960848916) (lf 1941613)) (node (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 1008925627905638600) (lf 17181909176)))) (node (node (node (node (lf 1204357) (lf 141304224653501) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 1785861) (lf 127005338443943) (lf 127005338443943)) (lf 141300197695665) (lf 68725718556749)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 13422362641) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 53332689952801)) (node (node (lf 48930482233367) (lf 3309885) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 130857387475110)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504349) (lf 138552827412566) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656897046) (lf 1135037413930598604))) (node (node (node (lf 1220741) (lf 141304358887615) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 1187847) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 139103322218701)) (node (node (lf 1812111379) (lf 3424537) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 972891882211819716) (lf 141302345474257)) (node (node (lf 120407194837147) (lf 3424585) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 12886425658) (lf 105015642742935) (lf 105015642742935)) (lf 53331750412361) (lf 6778593321)) (node (node (lf 1008911880453079184) (lf 3408249) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 139101174472885) (lf 128658162139236) (lf 139101174472885) (lf 139101174472885)) (lf 66526426882133) (lf 69826438324271))) (node (node (node (lf 900799099506311300) (lf 141304224555201) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438613270563) (lf 14227767303) (lf 32438613270563) (lf 32438613270563)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 15301640216) (lf 97318524526761) (lf 97318524526761)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 4093911069) (lf 3539285) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719529) (lf 15033958496) (lf 106115288719529) (lf 106115288719529)) (lf 5839151171) (lf 109411845445267746617638954)) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 66526963769369) (lf 7449976913))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 16912449543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3473717) (lf 30238650343447) (lf 30238650343447)) (node (lf 837769598329962642) (lf 126455112319016) (lf 837769598329962642) (lf 837769598329962642)) (lf 13758980293) (lf 15839568036)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091610) (lf 139651399532616) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 119311307415701) (lf 7315742765)) (node (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833759) (lf 1117015867454554312) (lf 140754200232120)))) (node (node (node (node (lf 1335431) (lf 140754468831420) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 15301640197) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545760) (lf 123709890978005)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 14362001425) (lf 12684992677) (lf 12684992677)) (lf 8486466157489772093574) (lf 12986944728738600517664)) (node (node (lf 84628054144109948558278664) (lf 3547567) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1396149973103861798) (lf 12886392886) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448523) (lf 6913040425)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810925) (lf 15436824678) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991) (lf 9298226494919463764140))) (node (node (node (lf 188423) (lf 140754603065534) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 11274616839) (lf 97318121824393) (lf 97318121824393)) (lf 111063963566275) (lf 9298167940976811344076)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 972891882211819656) (lf 9445746397716005191888)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 14631256122) (lf 31339772813337) (lf 31339772813337)) (lf 6510223433) (lf 8120770601)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971869) (lf 128658296356966) (lf 139100905971869) (lf 139100905971869)) (lf 53332287348761) (lf 131407411994831))) (node (node (node (lf 237573) (lf 1157564759124213952) (lf 237573) (lf 237573)) (node (lf 58827831861283) (lf 1785863) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 12913288357382309134366)) (node (node (lf 83417800140907063963435012) (lf 3162411) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 16912449560) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184565) (lf 16644571256) (lf 136902151184565) (lf 136902151184565)) (lf 48933972369429) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 136903762043093) (lf 1007715))) (node (node (node (lf 253959) (lf 3514795) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 196625) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 47832447049751) (lf 3408183) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387141674337476628) (lf 139649252048936) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832771277) (lf 1892455)) (node (node (lf 6375612447) (lf 3195235) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 125358553464916) (lf 105016045559979) (lf 105016045559979)) (lf 120960776315028) (lf 8389501029)) (node (node (lf 30239321546787) (lf 12214255621) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421881) (lf 122610245001371) (lf 8523833451))))) (node (node (node (node (node (lf 155655) (lf 68726792364093) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 1572997) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 118209782145171) (lf 3178809) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622757) (lf 116560312827956) (lf 12416622757) (lf 12416622757)) (lf 8707854109071898132676) (lf 56631493189671)) (node (node (lf 6375596055) (lf 3391845) (lf 6375596055) (lf 6375596055)) (node (lf 12819325099) (lf 139652204838996) (lf 12819325099) (lf 12819325099)) (lf 52232775721043) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 69826438225983) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 15033573472) (lf 3288719403) (lf 3288719403)) (lf 5436416069) (lf 141302345490653)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 12819308727) (lf 123157516910646) (lf 12819308727) (lf 12819308727)) (lf 14966972619) (lf 8121016361)) (node (node (lf 10625473221738958618640) (lf 3391859) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115557187741) (lf 125359358771296) (lf 106115557187741) (lf 106115557187741)) (lf 122060287959190) (lf 7449960527))) (node (node (node (lf 1368199) (lf 141304359002337) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 12214919222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 12482723864) (lf 12819226791) (lf 12819226791)) (lf 1486230763086635074) (lf 9445746396616225063072)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638497305) (lf 136351925076026) (lf 31339638497305) (lf 31339638497305)) (lf 941365585509941392) (lf 59930565173323)) (node (node (lf 10699552938607316860963) (lf 3391869) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 9298023808193998979228) (lf 138554169589866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526963769429) (lf 140203773452463))) (node (node (node (lf 1679505) (lf 3195139) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 15301927012) (lf 129204227498147) (lf 129204227498147)) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 117110136348821) (lf 3457325) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482915) (lf 12886278184) (lf 1482915) (lf 1482915)) (lf 5436448837) (lf 55531981545509)) (node (node (lf 10805813397) (lf 3342685) (lf 10805813397) (lf 10805813397)) (node (lf 1116994424628740264) (lf 14631370824) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 12544200349672429731908) (lf 1071986469458493610)) (node (node (lf 125905424130211) (lf 1106053) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117047) (lf 136904298930389) (lf 206716306915384)))) (node (node (node (node (lf 548883) (lf 14020088513050138345532) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 963870385950048390) (lf 3506491) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 15973802150)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 126458199326806) (lf 855787295844155546) (lf 855787295844155546)) (lf 47834326425623) (lf 139104127639725))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 16912523388) (lf 3825541157) (lf 3825541157)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 15436226662) (lf 4228243499) (lf 4228243499)) (lf 119311039013063) (lf 141302345490641)) (node (node (lf 1270046982769180699) (lf 3342663) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292327) (lf 136351656640566) (lf 12819292327) (lf 12819292327)) (lf 16040845519) (lf 827433)) (node (node (lf 123708011454621) (lf 3539315) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (lf 1777753) (lf 8523735087))) (node (node (node (lf 79791760533807327459983364) (lf 141304358772929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099802173576) (lf 1572999) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926681079912863791333380) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 3227941) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 14362001432) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 6778806307)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 11511308765289750265880) (lf 14228652116) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5839167571) (lf 61030076801067)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 139654889193596) (lf 69823216705591) (lf 69823216705591)) (lf 66526426865689) (lf 1144045712696787118))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 15704580202) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 140202833862815)) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 1499283) (lf 14631108648) (lf 1499283) (lf 1499283)) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (node (lf 34638576050203) (lf 128656283091016) (lf 34638576050203) (lf 34638576050203)) (lf 12544200349672429617172) (lf 7315742821)) (node (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 1117015867454570708) (lf 140754200232120)))) (node (node (node (node (lf 1335429) (lf 141304224522429) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 1785989) (lf 127005875314855) (lf 127005875314855)) (lf 141300197630113) (lf 68725718556701)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 13422960712) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 53332555800657)) (node (node (lf 48932092846103) (lf 3277119) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (lf 7449731143) (lf 843877)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860085) (lf 139652339056726) (lf 68723570860085) (lf 68723570860085)) (lf 12617969311018801217558) (lf 1135037413930598572))) (node (node (node (lf 1351813) (lf 141304358756543) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 1187975) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 5570207763) (lf 3490073) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 141302345474209)) (node (node (lf 102814874558611) (lf 3457353) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 109963645616186) (lf 855785096552431766) (lf 855785096552431766)) (lf 6510223439) (lf 991305)) (node (node (lf 1008911880453062800) (lf 3424633) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 139101174472877) (lf 136354743648356) (lf 139101174472877) (lf 139101174472877)) (lf 48934106603545) (lf 69826438291535))) (node (node (node (lf 237585) (lf 141303956119745) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 14228185172) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 15435874328) (lf 106114751783085) (lf 106114751783085)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184567) (lf 15302393956) (lf 136902151184567) (lf 136902151184567)) (lf 5839151123) (lf 109412288176133265261412394)) (node (node (lf 29139809902627) (lf 3408255) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672799) (lf 66526426767385) (lf 909393))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 16912539772) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3506485) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 128654135607336) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 15369535652)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (node (lf 11585104750433446215706) (lf 117661971955796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 121510330671253) (lf 68726792478821)) (node (node (lf 8412526037914533249156) (lf 11275378728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7084410014100092207262) (lf 122610379350219) (lf 8523849851)))) (node (node (node (node (lf 1597575) (lf 140754468700348) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 15301910628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 14362484822) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 12986944728738600452128)) (node (node (lf 84628054252200188107210772) (lf 3490115) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1396149973103861782) (lf 109963377180726) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448519) (lf 991335)) (node (node (lf 8191210140627843104918) (lf 3408241) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 15705260138) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943) (lf 1135037413527748780))) (node (node (node (lf 319495) (lf 140754602934462) (lf 319495) (lf 319495)) (node (lf 101716168335497) (lf 11275395112) (lf 101716168335497) (lf 101716168335497)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 10109185061857406386195) (lf 3244315) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 972891882211803272) (lf 8302034753247350751392)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (lf 101553310987325458780586000) (lf 13282196221107966115880)) (node (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (node (lf 7084401006900703232156) (lf 136354877866086) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882121) (lf 131407411994799))) (node (node (node (lf 368669) (lf 1157564758855778496) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 1785991) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 83418980732527781374738436) (lf 3195179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 17046683672) (lf 864788446912544912) (lf 864788446912544912)) (lf 1679437) (lf 6778806341)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280873) (lf 16913006716) (lf 136901614280873) (lf 136901614280873)) (lf 51132995624981) (lf 131407546245291)) (node (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 123709622509769) (lf 1007699))) (node (node (node (lf 385031) (lf 3547567) (lf 385031) (lf 385031)) (node (lf 4094009387) (lf 1187864) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 84022336846697872777953286) (lf 3424567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112755220) (lf 100067638165556) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906513101) (lf 7449927779)) (node (node (lf 2080595991) (lf 3228003) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (lf 118761551593620) (lf 8389501005)) (node (node (lf 30239724216359) (lf 12214902838) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421857) (lf 122060556427466) (lf 8523833403))))) (node (node (node (node (node (lf 286727) (lf 1711436586065690716) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 13422362629) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557171377) (lf 1810525)) (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 12214255633) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 3359035) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622741) (lf 117659824472116) (lf 12416622741) (lf 12416622741)) (lf 1695823) (lf 13208364209366475784230)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (node (lf 12819325083) (lf 14631485526) (lf 12819325083) (lf 12819325083)) (lf 52232775720983) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 1720444884832075870) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 16643981317) (lf 2751782949) (lf 2751782949)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 123710025179345)) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639143) (lf 125356540198966) (lf 12416639143) (lf 12416639143)) (lf 16040714443) (lf 6912811049)) (node (node (lf 10625756950164884652048) (lf 3424627) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139101174472891) (lf 126458870415456) (lf 139101174472891) (lf 139101174472891)) (lf 118761685827734) (lf 7449960495))) (node (node (node (lf 1630343) (lf 141304359002305) (lf 1630343) (lf 1630343)) (node (lf 828759099802173604) (lf 12482723847) (lf 828759099802173604) (lf 828759099802173604)) (lf 55531042054213) (lf 1826911)) (node (node (lf 1237139) (lf 3457315) (lf 1237139) (lf 1237139)) (node (lf 16040452263) (lf 1572888) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 1286173) (lf 3227987) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 138550948364346) (lf 66524279119913) (lf 66524279119913)) (lf 1008921229322190992) (lf 59930565173291)) (node (node (lf 11208532131) (lf 3416479) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 53332287332377) (lf 1144045712696983758))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 8412670170696942895236) (lf 140202833862871)) (node (node (lf 810733704834072708) (lf 3178801) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482899) (lf 109962437656616) (lf 1482899) (lf 1482899)) (lf 6241787981) (lf 7315693637)) (node (node (lf 12684894365) (lf 3162463) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 12544200349672429731860) (lf 129758144315562)) (node (node (lf 125905692565667) (lf 139269) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 136903762026697) (lf 141303956054201)))) (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 14362001413) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728433) (lf 68725987057741)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 1572881) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3522875) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 15503769766)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (node (lf 1548349) (lf 128657222615126) (lf 1548349) (lf 1548349)) (lf 12617996333166656897094) (lf 139104127590605))) (node (node (node (lf 565253) (lf 14093884496544365527102) (lf 565253) (lf 565253)) (node (lf 2751766537) (lf 17046683653) (lf 2751766537) (lf 2751766537)) (lf 5570617411) (lf 139103322218709)) (node (node (lf 1204243) (lf 3375385) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 15704342545) (lf 7449468971) (lf 7449468971)) (lf 119310502125705) (lf 141302345490593)) (node (node (lf 87421711769747) (lf 3375433) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292311) (lf 138550679928886) (lf 12819292311) (lf 12819292311)) (lf 8781650092566125297862) (lf 8121000009)) (node (node (lf 864779649745649808) (lf 3252619) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557138605) (lf 139653010145376) (lf 106115557138605) (lf 106115557138605)) (lf 53332287348821) (lf 69826438324327))) (node (node (node (lf 79791760605864921497911300) (lf 141304224751841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828759099802157192) (lf 13422362631) (lf 828759099802157192) (lf 828759099802157192)) (lf 97926681115943859833552900) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 3309861) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703017) (lf 1785880) (lf 3288703017) (lf 3288703017)) (lf 129207314784459) (lf 7181492323)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719541) (lf 14362869846) (lf 106115288719541) (lf 106115288719541)) (lf 5704933443) (lf 109412288176133265261609034)) (node (node (lf 1368227) (lf 3539325) (lf 1368227) (lf 1368227)) (lf 69823216705583) (lf 66526963769417) (lf 1144045712428351662))) (node (node (node (lf 1679517) (lf 3293443) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 16643981319) (lf 129205167022243) (lf 129205167022243)) (lf 43435608825923) (lf 122610245099727)) (node (node (lf 30238247673875) (lf 3391797) (lf 30238247673875) (lf 30238247673875)) (node (lf 1532067) (lf 123156577386536) (lf 1532067) (lf 1532067)) (lf 7315628109) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3375457) (lf 14832607389) (lf 14832607389)) (node (lf 67624193450011) (lf 136352864600136) (lf 67624193450011) (lf 67624193450011)) (lf 121510599237829) (lf 8389501035)) (node (node (lf 125906229469349) (lf 196613) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 1117012018962530504) (lf 16711876792)))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 12839366271999003951132)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 14227767313) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 53332555735073)) (node (node (lf 18143619751945) (lf 3309887) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (lf 7449862223) (lf 8121016421)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860077) (lf 15034171488) (lf 68723570860077) (lf 68723570860077)) (lf 12617996333166656798742) (lf 1067481769849749676))) (node (node (node (lf 1613957) (lf 140203773386943) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 196615) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3522841) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 936859236700815496) (lf 141302345441489)) (node (node (lf 120407060603027) (lf 3539273) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 991273)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 138553766936676) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348809) (lf 69826438291503))) (node (node (node (lf 368657) (lf 1157564759124410592) (lf 368657) (lf 368657)) (node (lf 32438747488291) (lf 14362001415) (lf 32438747488291) (lf 32438747488291)) (lf 125907840311491) (lf 12913153249393488019486)) (node (node (lf 46732801155093) (lf 3375401) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 15704342552) (lf 106114751783081) (lf 106114751783081)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 136901614297257) (lf 15436611686) (lf 136901614297257) (lf 136901614297257)) (lf 12470386349580669698066) (lf 109412288167125515646877738)) (node (node (lf 55528894275619) (lf 3441023) (lf 55528894275619) (lf 55528894275619)) (lf 11732412989545260630046) (lf 123709622509781) (lf 909361))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 17046683655) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3522869) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661720085) (lf 136350717116456) (lf 33538661720085) (lf 33538661720085)) (lf 15906480331) (lf 129757741613220)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 11585104751532957843482) (lf 14631469140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 120960776315076) (lf 68726792478797)) (node (node (lf 8412526040113556504708) (lf 12080021509) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371810785588483047582) (lf 122610379350171) (lf 8389615723)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 139103322218715)) (node (node (lf 139273) (lf 3391763) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 1785873) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 12986944728738332016672)) (node (node (lf 84628054252196339615170568) (lf 3178821) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396146674501730326) (lf 116560447045686) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966989007) (lf 843849)) (node (node (lf 1318945) (lf 3457393) (lf 1318945) (lf 1318945)) (node (lf 11658900734477227884572) (lf 16644784248) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 119311441649815) (lf 1957999))) (node (node (node (lf 581639) (lf 1153061708313116862) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 12080021511) (lf 101716705222821) (lf 101716705222821)) (lf 46734143692867) (lf 9298167940976811344028)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 11274616856) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 120409073901723) (lf 3457359) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772715033) (lf 125356808634426) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573325) (lf 1925227)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401697964) (lf 138553901154406) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106505241) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 1157563659344150720) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 15033171975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912512144) (lf 98967321215016) (lf 864788446912512144) (lf 864788446912512144)) (lf 5167996997) (lf 6778806309)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184553) (lf 17047224446) (lf 136902151184553) (lf 136902151184553)) (lf 46734814781461) (lf 130307900137643)) (node (node (lf 88255274378863047984037892) (lf 57349) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117051) (lf 136904298930391) (lf 811091))) (node (node (node (lf 647175) (lf 3383707) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 11274616849) (lf 7315234859) (lf 7315234859)) (lf 98531217821732469624815622) (lf 8265145767599913156766)) (node (node (lf 84023517438318590189256710) (lf 3473719) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387141674136010772) (lf 102266661453876) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14832738501) (lf 7449927719)) (node (node (lf 4228112411) (lf 3260771) (lf 4228112411) (lf 4228112411)) (node (lf 12685107371) (lf 128657088397396) (lf 12685107371) (lf 12685107371)) (lf 120960574849172) (lf 8389500973)) (node (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744829) (lf 122060556427418) (lf 8255266875))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21243f442ab8006044c088817d00b600044ef82ab190d33d632385a4999f175c33385a4997319cc2d548d198fe281a155c31b041732e447c42078f3e1c32001c113022205f4076820b199e03dc4fd8003055633a46608a26800727ec4f981f900b6000c00089df078e0ac410388d110ce22ec094836b066a0d5c513802d05c227dc678cce505f10aae0be81110416333c07b89fb13e633d4513835705c227dc17489ff19e20aaa67ac1110226333c07b8ce993f600b401582e119d133ce26a860499e30e545158a03191f21443f542ab80b600b401580030002277c18088ed10fe241c1b882ab191e081a676c61b0bfd21f643e88f6999f283c10589f3024a03b46768a2703f233c450f89e113d2009c63d8053033e280c1af824d05ae333a678ca0306be1fbc2f0871f140d33b60fc871d19da287a677c87f13a220a2676c70f19d7123439a8a0699d327dc673c2fd19cb23bc43a8ce393661f92670c3b500e5337e43d895099bb330c3f54cdb8ad233664c489a1129d330e42588511985335e17e8cd592a2334e4bb88f499a3271c4a54ccf93d227843f787eb0e1e101424a859b033a026a666c35d0fdd332e2d2865d142533261ac81ef048d331e4d88cc593a62742654c9e1004e07bc17382e50dea114c0124c858ce216aa105c11101da082c64280f713f61cdc5138ca9198333045014cc3945e1fd45154cc186aa1fac174885113fe1fe45154ca983f232a465fc2e913fd32a665488ed10fe241c50182e113ee0d5419a83c70fd60dc44288395145532f62f287e89977274465cc87f196f26c43f24cb593c2009c659c2ed19630bac01248d3935e234a642c17d00b600044ef8a0f190a321a657c851195b0d543f54c8583f207fc6428a1e995732543f54ca985c2327c4fb4ca786e2329643f8906994727a44f08355066a0f8c1f0809a9943211c40c4c9f805a00ac17e4c9d86aa1fb264dca0b140e32662468c7e992f117c25e4c8d810e323444a4c9586b60bf44fb4c938f0a206a105c721041532462f387e8990f040464688a8841705f4155805b000600044ef8c870416323e4688c8d90ce22ec0954c8b92b232264db89d6990f287c0fc80f7141e321663d8739140d320e0438481112e24ae4d7892a99030d3c63e4c7f8bb2169a62ecc5d11dd31f61d9842098f7123438748e19336238263cc39505f131de36885530fc131d63be877f00bd319627a8c6498e7176c2d24c71884e137c262844d18df24e44df891e98db1bd4379850108c530562958c1498d71f14295809a98d309bc3b44c678d921db43a84c5b8d921dd43a749939386274c4c94c338a4e3056164809a98271354137802497f330546198ba90ff62ebc5528b9717f2298462183ed182620ea5fccc3317521fec5d78a61154a2e5c60a8c430f8a2e9c3fb8bad17f220c440e83ad14320eac03988190f1e316a60acbf9172e318c60a4c6589ee2062631c3810bfd30565fc8c3317521fdc60a8bac97f330cc5d487fb175e1fdc5d68b97154a298450c86290c5601cc1d58bf918be318c609883c98c7310c2fb8c6184c20e3262fc3ef07da026a609cc3317521fdc5d687fb18262eba5fcc2f114c22864177802518662ea45cb87f7175a1fec5d7867509a218141c38bf9107931764e389b298b71c545d24c5995a2035c585498f9342263a62bc203040a300e601801098ab0be4629c1d30ded314621e86f098730fbc33d8840986f032c17e4c33986e30cc1378a6114322e5c26a8c38989f05042ff4c4d81ee0c72625c1ff0635312661f8954986f30cc1368267154a298450c8c3718922ebc3fa8bad172e04fc09c809b181e01cc3b086290a5a17f2624cc37186609b41338aa514c228645cb813f0272310c61880730bfa311e2818760986f30dc3028b96988b16b42d18bd2986f30cc1368267172e2a945308a190c06310c5d787f5175a30dc3158072988719dc33a809a988321d447782fa987f21fc4a44c23802207746114c378c52180a61ac62900e530ce5308aa5186a2ebc6198c310ed2286461b8c3a986730d45d78c3314c2286417782f1004a30dc5cb86770c0930f61d68c0e986b30cc5528a6114321fd45d68b97186a135461dc2ef18730bc40124c358ece303c3158602986730d450c8a6105de00945cb8aa514c2286409f8139184e13546078769175a1fd46194c3789aa2e5a61ac141172d30ce5d78c318f821efc04d4c2f912a30b602f8c2b90ce2222614c8610021309e26a8766984b0044611c05f10c226fc4434c21937e218260fc9b1183b274c47c4c1b908620e260cc7c517ad305e421883a982b1fec5d7881d1827211c5a94c118e522e92607c78d0f1601ca606c4d3181719d42fe4c09879a20a2603c48d0b45120e2418c0589a210ea601c08710ca270444a4c0190ce2ffe44a808697fb201c5fdc87713912fe6423884516a52fde38e8ba697eb12345f9c20f0e1d2fc62468bef842a1c3a5f6c45f16cd2fae5e987e497d31c745ab4be78e3a2ca25f2c1ef0de92f8e38e8b0e97c31c745be4bdf8b5a2f4c2bb845f17bb2f745c485cf16c52f762dc85bd16cd2f6e58d833d16012f5e5eb8bd9976a1c545de4bd78e521c745d84bd5971616e45d24bd397a62f545ba85b916f12f562e285b317112f4e5c08b910b5e2eaa5e8c143002601ca5e7c0330182057c0a1808900e5) (ReplayFast.packedGroup 6 0x32d60898a0319863552089c003022603dc4fd8d8b196a34fc5134d9788be1bc269fcd3f1aef0d241554d3f805600a46bb4cb5822603dc4fd812505c227dc501835505d227fc65a87eb005a00ac4288a2b072a34fc17f4bfb97f623c21b7c60b06de34ba6cacbfb1299364e19b87ea9b2332b45014d8f842a1c326c6c64b1055362e2d685c10b76289c50b87e9190f2154501411382fa016c00089df02260c4c6434d898cf2361e3e188389b0b12a45034d83891a1c2a654c7230e2e32a26c0c8271aff33144b74d6d805a00ac0148123060235ae09488b0858b0b1404d4d69929a1a84684c87712e530fe3d587ad010d0dbe4a8880b10f6273218acc3f13a104561a887ec8227283c001817d01da00ac01489fb1406044c18a811506de289c6848d769acf22d443d89bb0fc935863278d578d3e143628688269a1317342ea8d4f1416281c51783cd13fe31fc24289e1004e30ea1b7ca03005600a46aa8123116221d44778caa862f0d6c3f64115805600a408a8a271aee35a46b3836e8253271c4774115824a016c4f3802b005200044ef88551096285c51783d3079a04a445d8867112a021c32787ab0a6a347c4e889d910fe21e4457896f127e048c34e8d691ace181c5038a0b142631fc2368603097e1462089c00301da00ac0148d6b022a0c5c6848123116222d443a887b11de26ec65581129a4b0ecc6924cab805a00ac6554d538cba16926a1c02d005632543f64d099aae16b46848a270b9a174c2ea8a0b142e281c0fc89e913c231fc2d28529091a191c3348a1f013607fc4f982d71056274443f88ed005a00ac17e871713ee332450d4d098b5a07e46848a0b0b96281c63d87f1143e0d7c6a94d09805a00ac63986470fda0d6c6a189f6822b35ac00181151a120cdc1a187eb144d26164e38984822b35ac07685ad022a1fa45138d611a9e28ba6b5c00302fa03b401580291ada0c5c6b58123115e22d443f887b13a226ec6bf8a171b0228bc42581129b03016c4f3800113be20ac414864f056632326bfc855022535ae6b38a0b1ad2281c2d68c7f091a287c6b58d7d98fe123450f81ff1af727cc6b7c35f0fdd35b6001802b005235b46b78a2f109635e651383431aef1f946bac1231ae726ec6b8c977116935be017802b1a120cfc19d834313e627dc513885510a2285c5158d6f1416182c2b689491296253443f887510ee27444b889c910521a843e988069adf176c6664d09805600a40918d09115d35b607681151ac228bc4258d4f144d35862d68d609acf17342e38d669ad71c745134c89991220a26b0cd610b4935a62e885d51acf285c42a8a269acb121461d4d579aae28ba64dc5d10b8e326a6b1c7af0e0d3586323882b1abf275c43b88fd0635357622d85769ab717342ea836f94160dbc5034d5990ee26d21b7cc7f091a0dba45cc9bf1171355e2d68d4f0fd2289a6aac5ad0fd1354e0ff89f29aa330ec4ff4d4f8b9a174c5058ccf142d353641585171051352e303838f103935264e088ba99d319c450941138fca289a001c1110226000c07b89fb140633a465fccbf07ca0f6451787fd13fd32fe6a48a2b0ff232fa6a4c9e913c20ba44ff87fd0ffe28bc5118a13108e20ec41e87c11885351e02d8001025535162f387ee9a870bf46a0cd3511d933a650189fb024a00b40158ce9144e0d5417089f705d232d44ff8c8f14560e5417e8d3f91e221dc4e488091016181c3b78a13144634f626a86029a7700b40158ce69a731f94663882a9a6f163c28a88269a6b21fc4e8882a9a6708c44f94d31861e1bda697c02f005633fa696c3510fd534560f786f299ff15342b44c3190f22362609c7e111da274c4d1436f8e3a287a155c2e113ed000e0cf817d024a03b44f489e100b6279c013800113be283c1558003078e0dbc4ff81291176219c44a88a90202280c68a8a2f0fea1fec1e98a2b1426288c04383a70a0e0e34178826d1826026c339860480070aac50780030222067c09280ed13d227845018cff186228bc3fe87fb13fe284c51183dd07b6026c695c66f1a53134c3024c3193d227841ef83e707d227fc04d87f90ffe19e45158a23108e30c441c4cff9a2a28bc3fe89ff05c627dc67f82e913f5349e3fa8a2b1426187c32e85fe9a4b27a40138847103a206c31b86391a3b1e4403942ab8556283c0be805b0002277c64383c7022205f409280ed00b6279c016802b0002277c68e8a2f079a0f4c4ff812905c622e445d89f710c6219c17e88c1112a23b40d3808710fe193c4e88d1e9a470d7c3f54d218c1615b268fc7ab104d32a65038ca9143534760cf8d149a3722ec4e088a89a33191c4134d17879a343268aca1313d2278433885ff0c0a16ac0ce8841087213d42918c3109b1344e4d98d11938e2712687c2e113f5343617189fe9a17177c3ebc8550fd10aae50782ab144e000c089811102fa016c00089df0fae321a683c5db0fdd33e62ed87ec91af212c3f547d799f227cc6838a2f063600b401488f911fa21fc43b88d713ae08c43eb88289a0f33fc68389f69a1321fc47c831a9a0f280c682c84b1a070d6c3f54d018bc21fa267cccff13ee00bc015835d199a33e43f585df0bb628bc50b8a0b14062144515860b0ada25244a6887f10ee27444e488290fa2201a67fc02d00560bf467ec31b19f730744764cf986ba1fac4258a0299ef)) (q (ReplayFast.packedGroup 6 0x2ed43958bd71b3712345b74d919b223666319878f1031364668e8819103618d46704d8b98ca135a6c2c839107a0fa460a4d7d8e721c845b7848d177935ee27f84629af335dc5b385df16c535de2f085e9171135a627f84689acf359c573872d16d1359e39c872b15e1356e05480ad153a2a942ef86c29aa32e2c38a8b8c9a9f353c51e8ae701361c7c3e18af29a9f1ce4528809b0e421f0c5b54d339a421e3c3c88d329a8f00d401b8a090e6634d637a8a1c9a6730d40398d25876e2072690c81910360ed461a4d17868a012c0914d0f972a176c5c24d0d8c0a17f42d580c50c56050a61ac62b186933ae1f2883c99d3122c3854cdd88a61bd2667c5b31a5d332e16b824c99830b641274cbf841a092a49ac9a1126932ae22f8ca98ed61bc264dc1f90e25321e2368712987f0f346c649e799a226ca4c4c29b00e5259e0fc870c922b0cdc3f648ef90fe25542c748d9900e234666289c2913b274c4c1487b9916163a43cc9b712b11a4e00089ee8557274c4aa405b862a209a000c001144e016c07b89fb1aee0aaa18cc08707ae22644cd8914855700045138c9b005a00ac3f289b310ea23bc17e805b13ee03dc687405b8002289c02d834906860aaa02dc05b01da326c0008a270fca280c3ee802f005a00ac4d9887511de252c17e856913ee282c3498a2f06321c5c50d82e313fe1fe46928a2a8d271ff4686405b99360004513805b069234ea02dc05b05570aac4fd450d8a16143202dc0ed1936000451389f710f6280c1a1805b145e1a4c51583b3103a181c61f802f00561f944d9887512960c644c446938686283c01580291ace048c0cf8693142e1f946678a0b0cce00bc0158029136626e443a8879129624d444e8cca8d270d0c3f289b310ea252c45d8a0b0e3a0c665078a1f0e6a33ac468405b93ee21ec014802b0002289c1a18c9b141e03b40798a031ace048c0cf805b13ce1f944d889b3137221fc43a887913a2252c46c8935063220a441585170d26069c460886312ce195a18cc02d00520f1c18c83cd13fe0e8420e841b059a0d646994c3f8e4a32a44f9489d8bba15b450386070b561b042368531095121ee0008a2713ee283c64d80ed14062274515884710a628bc50b83430fca00ac01489b1136626e44dd887f10ea21e443d89d1129624d445a81230d26345c415489d940600045138343193603b43f289b310ea252c44e8a2f109a285c45d8a0b0e6a281c2ec8ce90b4922ee017802b1a412276014802b0002289c1a18c9b0fca26ec43d88b5024626e443c8935136221fc4e880f301da016c4f3802f13be227450b81a71182218c44988bb1052209c1e9808719ea144c28585dd1b0922ee4f389df187d2276410800110021a2442b4693805e00ac01486470d261a3c2b68a0b0b4a16ac2ec846d1b0921ce4b6886d810e21cc44e436f913221b44b48656800322ec07b8001198227ea000c8bb01ee27ec0008c9b02220dbc6c94907872a0dca1b7c02d005624c417089f714062154428884b05d2285c5158a2f13fe192c1ca836f05fe282c47785e710ea281c4b8853b0d3d000645d80f713f600044838d90931315b45054907920e321c50b490793f6280c428884b05d228ac51789ff0c960aac016839518f223b4478887f10ee241c4e889c906ea209c40482510f3e1e8c3b58763144522ee64d80ed141e22ec66e8989142e177c6654989995632fc2ed8988997f1fa4655ccc3140522ee5078c9b117604446c989310bbe176c2f08a171416281c501802f00562144515860b0a7635a42b64ca3929632564e3897092630cdc3f748bb941e326c45d89310bbe176c50b89899416280c64a89e9005e00b401580270ada181c3058a2b103a20641c783b3076e0ed43b589f700e60c043c7856911e6286c3ef887913121bb264ac95110f623d465549e191e20dcc43b890a926322ec3f4492f886a126245dca0f193603b4017802b005222ec2ef85db0bc2285c5058a07140621444978a2a917722ec5078c9b01da00bc0158a0310aa214450b8a2b1262282c305856d12a221ec47a87ef005a00ac64a4931909628bc42a8a1713d22784017802918e6169c323846d0a5224c4503853b095224cc43b89730d32181c2bb8a13086a19cc24c809b197e27ec10d8ca2997f278401383cd1aa124c62d3848d197d22ee5078c9b01da00bc015802914062154428884b142e28ac51788bb0bb617845058a07125f182c29d856d129621d449889710952351c34c48bb805e00ac01488bb140e14ec4978a0b0c1615b44a58875126225c4254869908da191c2d4492f8a7600bc0148c730b4e191c23684a91a6a24ba45dc02f005a00ac45d8a0b0c1615b44a8887b11ea32543f748bb98e6191c41589d710ee23f465a88bb13f5351e323846d0b55350e1a887ee9937362c64d4d3f8752207a693c3b31039326e64d8a27141e03b46ad4c9b941e280c2d680ed0fd216b442a8a17193632fe50f87211af532d61aa87ee917735f418d47b58f6a209a433c3570fdd044e2d687ee800716b466640018226000407b89fb197e280a000c17d1a8e22ec43388a9000600ac014800113be040465a8d79196a044c50780031a4e337619b8cdd1405349e3ee802f005600a409188b110ea23bc4a585691416176c5018cc31a8532d65078113024a03b465a8a270ba6353c50b8d27145d) (ReplayFast.packedGroup 6 0x194030834f0c86199c338863c9b7302ac054882d104e0f1c3fe8e049acb2a341748a888c8701940308db90c7a17d41a78aa5157a190c54c86470c0e02340458d65151239f454a8e83156a3a2473487cd0e3a360c5564e89957a0d3c3218db9154a0194030863d0bea181c6b28a890c8e2a6473e8a951d063a1e55a8e858e522aa2741c5e11cde2ab43f783570e422a0273ece5f12de21fc4e88e7d1d032ac473fc7fb1c4d39f67348e718e562aa2734c08b00c61e143b382e905d609c26b2cabd1532191c73487dd0ff62ac47388ab51aca2a542e18e5f12e221d44a58565087a111c55487850de1359655e87fd1aca2a3273dc0ad014e12ea6b2c5e1015a029c25d8a3513da359273ac715155139c62e28e711ce939e62468aac9ce31cd454a85c51cd21ff454687dd136621d44a58565087a39c473bc71d155939c651a89ed091a10ec61d4e699cd22ab47388ab50b8a1cd454a848d1cea26c443f89d11bce209a73ac7e51ce70d0c53e4e719cd22ab405580a91cde2a5472f896f10fe27444158a91078e0f344288e049cdf02b40538e6d891a178425d4e6b8bc21fba734c7a9104e274443f896f1cbe2a5438e8ab50bc2399e3f48e6590a22a42731ca7d03a6398606b82fc9cbf170c72ec53b0d3136e66dc834e9cb7275c72cc9b711f926364db898c9caf1e143b04e498f461d845584c81815602a46404643869e019403086450cba190a1a7c08d011239241a786849c9301940308e490c8a19843214e49869e392432385ed0c0e39447064e558a76163c4aa887f12de1a62729c06313da072c0f94e5195322a7455285af14fa17ac7288a8506b62a42728c54d1b8e252443f89551c6e2a24727c355152139364ae8977120139164ab89c7134938fe2c78c490ac90d3e3518a911c8a2a6454e8e3f156a191c3038a7d069e2a742d98e4b8156029c3f2833706920d2c5428a811b92093c55681ef0e2e2aa21a7c5b30a9a02ac05489b1136621fc43a89551296271471b8deb1512035c542834f083e10841ec838f07662a3455c87f9101539267228a99153a38fc55a85b30a9a191c303808d01121a145488a7d1b5e1f944d889b310fe21d44aa894b1c6e37ac54480d71c8f0b845424daf815602a419b83431b5d3916046808900ca018435286850c8a390e4238a909a1334244da4e3f9c7e390635287e89c7f0234044806500c21a1432288430fd138f654280d714f938d62368e349c770aac4d84e398de22aa271bc0f70b2538d625d8a949c6703dc43f89550b2538c670a82fa86f7022c031883b10361d8c1bd81d104e104563f683fb011602241d4811507e938a633086c09b7f15342b24cd99c5236fc3238a7d1bde1cb438a8a81155a38b454480f719b21fac41e833706ba0f1c54282fd1c5f33ec18e4cd995621db44218cd9157138b605580a71c570d5c6d24e15855623b26dfc5ad1c22179c54c8dbf1c5217a45528def15621b2436d806500c61e5c70a87f70ffe2ae45468843103620641d4838f0c0e2a146f58cd505fd38562a689a310fe25246f586070c162ae470a88189c5338442f48aa50bce2a642d68ab1157a1fec3258dbf1c4f1e8c4134e258f3e209a6dfc54d015a029c4e889d710fe21dc4a489591b7d384e1aa8a889347268c3f04cdb86ba1faa66ccab10d9237bc66d8aa50fee33643058e1299b3336454e85ad100e272443b894d1bd6384a711c64b157937ae2a6856699b3336c55285ad0bb637ac54c86ed0c1633626e4c0ab014e0cdc1a18dc89c431ca455a4e1f84321c4a70ec2190e1d336666c856c9c37187c40e4cdb8bbe336c54e4e1989b2181270bc2e1151138564218abd0f46383a709ca990bce38463958a949c1f192c4134cdb8b5a17a42f28a95153215342238cdb0dd9383642187ea9bdf37bc5484e0386ba382a6f7cdef156a380c1af835b1502076c5424e0383a6380c705c72d1501382607b8a7c9c0702ac053824e9bdf16b46f788751366380a703c3c7079a381620e83a71519380e0e980ab014e1cc4540824f066e1f92700c55310c537ce3ba880c9bdf37bc5408df30e622ad26ffc76b103d37f62a78551184937ee17282e7004937ce6f78a8103b62a144d28df29bf323e44e988ae9be71ccc54a85e70bc22a6454e854d15621b246f94df78fee1dd44044df58ffe1f826f9c2e30fc21ffc5464df1908620626f7c1d30156029c3948ab5049e37b61af8a909bd717842ed8a95088e2a626f4c31b1913322447e4de78f3e1c2a251c5950946047a432c9c110c930be61780869bcb03dc2ca4de381ee0c7a6f0c7590ea2138c2624ddf86ba093a6eec6251541376e06982fa99ff035c67f4dd98c3e2a826ebc6711541375632385fe9ba7221c02f4dd18c8e1b026e7c33d0fc937363978a9497fb2ff44da4dcb87be10726e4c24d042a2a226e3c5ad0bc22a7453e8dc58a9a370e06b8566980330044444dc186921f926dfc58f0ad211b421e84b69b7b2af4614c6611541218e4318c289b770f1c1c7841c9b7319745504db788ea163a6d7cdaf151136d65fe894c9b6726ec66f85669b6326d43f24daf87ca107a6d6c0d705f524e64df8938878310dc2798468877f0f0403683be9b571fd440589c310fe27446044da9818e04226d3c3531b4b08541264ce1876e33826d1c4fd09f21bc26d0c2170e1d367e10b870c9b3b))) (q (q (ReplayFast.packedGroup 6 0x12ac387870b0f9a20f41e3832b1d862a22733c1d305f938f639c8a809c071fac66c8e031c79356e1a78089146a2a746ad85ab1b520cc4733870f1559356e5508a9d069e27b451a8d5b0c0a3bb461d8493155a399e54e8e79156a399c2f08f078e3e2a526adcaa1153a356c73c8ab51cce178454a86250116018c4f68a35011a019421c84d908c63c1c76987851ce13c1e2f08a95011a10e403284d90eb63c12459c9b711653b967728f071965399e73c8ab51cce356a783c4390c093c163958e389ab7356c73c8ab5153a018403285db0bbe191277bc84b0fd93bce1b087ee9ab70d3c54e85a51de639e455a834f1dee1a246ad8f0390aa2a42780c9c9136e23c417d4ef7953a39e455a834f00c2019432285db18e6168c08285db1dee1fbc556806113da28d4046835106ae039c540857d125e325c38d8aa8926726dc4994eff8bb2301a77ece9515593bee4e48e59063939e673c8a9c9df3246c4814ed38ec21d8c26a81d11da53bde2498cb29db300840628e189d2b1c5c3918aa9152a176476c4e799d2a39e277ac3c708393bbe3fd88289c870f1c1a78e43107939e6777834f0b5639e4779c089146a36a243fc34f10fe20f2778c1ef04893bbe73b848d1c9d3bb604480611dd703240a14ee98f0a3a2a73cce791ced3b9e06b856c996727b451a8cb29dcb022403082e905da050a73ccaa11dca187c73c87e3069e17cc24685ab06621c3a772ce7900c201943228ee38bba393a770c021092604242d54edf888e15b26fdc9ed146a37ea76dc9c71db539e639a8e791529384e05680a7146a023425d84bd08a21272703c0ab01520f1c7038e13083d381e05580a91c0d39762db8e5c9c931e7c7244edd841e1c3276cc7231db13b6e4e288069db3325c54a4e79815a029c38e8e7909753b5e0f78a84992f02b40538c969dab26844cf4ed3987609c208ac06300c2210c40d87ed107a0fec08a837907793b4640887e89d9f279c2b24ecd9d42163a669c95119a60bea765c7a908ea3b2643d88269d8f393418e4ec586763b0a63ec0ab01520d6c63e4ec381ee035c6f5831d183a2522190c59506423b062368ebf83f21c3a44bc897010d32061a1834915222a246408a849b5f36bc5484ebd9afe1a6a75dc9730d4137261a58dc915013ae64238cea9d6f1a8475ac97712e93ace3fb876f100d3ac643f83df15213ab601081411c3121fe43f8ea790962a4274fc1d30de93a664c9875090ff21fc742c84d152121fe55a834f108221fc4088a3513da30ec74286f108a6393a745c4d5184e0e2c302487f80ca0184322887f0f7239da43fca3513da30ec03280630f321ca4554887788b21bc243ac46d01da165a1a7c34f152121663ee8592869f3a647458ab51d3a2a244258e9f1572216454e834f0c8e181c43b83c707be2a343fc88751d56202c542838f06b63ab243ac9c3138a21fc43a88f912e238243f685ad0bce179454a8e5d1549382619b8e09063921de42c8a9d1d323a2c55a8e9d1512212c74f80ab0152018c030841f083a0cdc1ad835f071e0f0c5428a8114fa03dc75389c3139221fc43b88f911e20c7c11382f89d5f1dac3794ea7871e3a7c55c86071016203c3fb876b15622a842fa837f0ecd3a7642580ab01520f941aa841e9d173a7470b834f10b22a7474f8ab915223aa453e8e8b136221fc4aa88f9136a21dc4e48e990c8e181c05580a91c6e0d0c07b87dd1016201c18e8aa1071e1dac3b783c70bea3ac2745c0ab014e3a2c1a1834b1d4d3a967528a809d5b02ac0548417106a1082754c5c114f93a7642c8a9d1d3a2a942dc8a911d32181c74f8ab9150a3aa44d98875138a3aac54683df136221fc4aa8859015602a404680890cfe17d47568a891d5e1f74403880b0ed61dbc1c78eb19562107441887609d5f216454e86471c6e29f2756cab9150a3a0e7418eab8ff20e544054ea99522216454e834f0156029c745833d068e3a9e5448a810e3a3a966d38aac9d1702b405387e50e5216b42de8e8b15513a8e3938aac9d430aac4b74e9f90b20d3c04680890c4a18bc33f4e9d869e3a6e30d8aa09843004461088c09d3321641a7808d01121a1430d868690b321641a78dd7156a3a5674a85d91c9d3a563948e9515513a5e3d488269d2b02b405387351d17325c54a4dd78bb61fa2658c089146a02fc084489d90fa0be242cc89d1bae32c41a786470c0e023404486a50d0617d442c8ab50bb62af455c87f515221fbc1af835b1d16274443f89c3100e1dac3bd8aa91ca61bca745ca89011628d4413882b1cfe1e7c3d483cd15622ab4546870d18d20872739c7cf0ec121666eb808d01121a9434185f70bea2a9444e8a8919622ae455e86470c0e1f8c42c8e731d2a100c2058e8b0fea022c03189b1136621fc43a89d1138a209c41588070f3e0f343b58a8d071a0bbc3b082729d2b22745448e731bae32c455c8abd0c8e181c74a8e8b9d161f9274ac7f5015602a44d889b310fe21d44e889c51056202c1e3838f082d3a4e468880a9d23201c747c8d1104d3a365528e8b8ba629f2727c735152922767278ab5069e1cd454a889d1ced393e1a785db1c9e1fba744c3d915193a0e1748a8c9cfb1a6c4058e699a2225c2702c7ef06aa216a658c34f011a0224312862f0d0522762ec80ad014e28d44f6848d193212d408284511961190e44e88f8869f) (ReplayFast.packedGroup 6 0xe9c40d4f498f3e3d243864f61936e25642c94f5d8f3e20947ae4f5f88da165a7aecc870b2d3d6e0e481f69eb31e7c67dc46d0e15240e127824d03a607e417c8cfb063d1e5624f8223152e282c529884b10a221543f78b8517062de42d68acb01ee0cec3ca831f03f2093402484af024222d44bb89db192a1e7c3d4871116f91e5607b864b0fea23e448189d3123625bc45789dd0d3e048464a8f150a6a013c3d687949eaf03dc5654f55991638da7a9cc3b1ea3121c3854f4f938e27144044f4d8832107c1d2818f03613d2e3878f4983f20c7a7a3ca99141a0e3c1d383a507460be45c1807303a61fd422e88090ed61be27a2c4f70f313d0e3d788269e8314b404d4f3f890a169a79ec5d302413cee22986f09e730e3c20782f903a6091a79bc18b1b513cd624285a29e6719c44204f31831205740d84f2f92aa2e02796cb7d1cd63cae38f8b608fe321543f8495596ea170456548599362274c4aa89b5136e275c42c88269e5311743784f2781da0cd2792c337067a2c141d084168f2b021c6e388808f271e4c0388794924f26fc4934f23879a0dca790cc0916353c7e037806d0f2d3c76312881d1e3717fc2fe829f02c231940394f1989161c3a78bc197033631ca0a9c9c912e6184440581530d353c561ea8f138caa20aa788c0f70b7e1652787c6390c6e01ca786c6330c6a01ca785c6490d3e14242c74f0980de01c41de4f078b5e36fa636cc6d1dcb00dc37a49a5934a1f82769c1e50de50b1602282c49da30fb441d4ecd806600dc2be4ec594ba026a743c3f3107939d66b582fa9ccf176c2bd4c5f8136317c33d883c9ccb29c404d4e518042391601182f29887310c2ff4e358d8e1b245dd4e2382c2180a6facdf51c8a38da6e3c9bf112536e621b84d893a32e7c2f38b64930f1f84722858e929b00cc01b857e9297210441c83df10bd21fe08a8e868643021c07e8899133622b208ac321155a39d44a68d5b154221fc3128a990a9a187c55285af06422ab42c180ad014e28d4046860712962a5423a8115157a261c3258ecc822b253443f834f1da204524a6cd5b154221fc3128a990c3e2a942d7834f0c0e2534421883d078e2a4463e8e9d150a2a247628a7c929b21fc7328321155a2af43d48aa110fe187c5528d5b0c96181c3128a99152231f46dc8a8513ae27444db89d3129a25bc6e389871529384e0878dea9c131fdc3ba8806992b1fd470749758fea201a43fc87f1ab60c842c18975155a1c7c7098a94861b0c3437a497590fe0c8455685e71e0d21fe1908aad069e02b4054806100ca191443f86c30bd23c1a43fcd5b06422ab42c180ad014e28d404686b110fe2a5473a894b897a12ec229849c90ff0c84192c71f15590c8655083250c4a399c71a8aa50642356c2c1834f0c0e252c26a86051dda3a2c1c3881110fe1fa43f58e231ca1252e5548a990b5e15342c189ed146a0234032846919662a246fd8a8512ea2a5424b84470e1615943dc894b192a261a4bac54d015a029c25e84b71b8e11b453e894901ee274c4aa8594864b399c71a8aa506422a846ad834f00c227b451a80650c0e2ae43228ed3187632cc5468a890ff225d42f387ef064a2af461f83cd13ae396470449758b06022c03189ed146a023454a84970e161ee44ba8abc9da7018c03284d50c0a3bb43ce8e8a9ccf0c8471a8aa51542356c045806313da28d43038e67157218943c28a990de215342d7843d0aca25244a589d3138e27444b88ed30f3e1ee455e89870c962a5441384530ffa30ec5464e67864238d45528aa11ab60d3c045808900c601844f68a3500ca181c40086451c862a544ba8abd0f7220e4420870b1d62212c77283f4864b0c841a7808b01121ee441c88411d62212c19283f492eb1fd43258e5d12e225d44e38977138a276c40388270ed61e7c7694e438bce325a71ac34f015a02a471a8a950bd23c0c3614e359ab60d3c1908aa11c6a2af430f8ab90fea186c54c854d0b06022c0318a35011a181c24f85b11cce1e7c7828aa91e061fd405580a914fa1fac7218949129a274c4db89d1139220a440583c7071e10745484e438ace159406b843d1c862a12782c77b088e3b0e4038ea79b2a159273cc9b71299399e3858497004613543b48605071609c271ac8491c071ee441c4987957a192c72f432186421fa45588321130e356c55086071c062a6430d8ea7154a2ae43b787f7157a192c46c8e7e9c072ac4190898700ca01842ac8f030c89261e6ad8aa1015a029c303861f0c4a2a9454c87e90a9a16bc4218abd0f461fec325882713ae27444db89d312b225bc2c78e5d1c690c8603080650642261c35886450bce2a542b780630f323c124c3c32100c601943f5879900c601844f68065130e19142f48e0315521bc43798463060a008c21a81f3046a1c3a701c5e91c21261e2b785e70de239c454a4951936e261a190cd5b1542189454c854d0c3e2a942d68ab1011602341908843157a1f3432587a30ff61c2c413846d10f50c866ad8aa10c4a2a647018aa90fd60cdc4a8835115120c84721c3050de90c8653e8d5b01ee160c550861f0c4a17ac54c854d0b5a022c0468607087a12ac2b2870b12921f344e98e4311f2255419049518c0e0d3c6ad8aa10c3e189454c8e0315521fac19b85ad0b06022c0468a8514fa17ac06b8dc712a225dc47a8e670dea)) (q (ReplayFast.packedGroup 6 0x2662449c4111a462e0444989598e522dea449c4110e02348c4788b8504720e8c54c8a0d074a01cc1d38b8307422c1409d82e908ba256456587f5163e2e0419e8c43091a224a621c45d0e1e08d411e89958df213f425b49598822348c4ac8239074e2e0c4788b850fea0e8458282e9163e2e0419e83a3153228341d280730e0204ec2a18c43091a177425949598822107c3808d2311e22e1411c83a1160a0ba458f8b81067a0e9c5c183a502762a647c5848d03623d340c585aa91e308e41d08b0505d22c7c5c0833d074e2e0c1c784110e02104c52a8a990f861ee43e28c5f16fe3cbc3fb88b58ede1ae67a487e48473283452a870111e21ae47c382388d732a6452a84130e02104420e86b91a4622d447846b98f8a1ae2478ca990e0210446918b81082604ec1748b1f14aa283420c841b05ae0b643948b7b1ee20b8c58286b9170a23c40d681ab00e6026c22e854309161eec2598b7f0bba1fec62148f188261c04208841b08320b5c6918b810e522dec16c88f11532283440d881d1a661e3c0b4863c91e3295454c8a0d13291ae63e1809b031e20f2208c70108260ba458f86b907420e9c208840f160a25645c08f25188a23c2760c237096d311635c83a5153228341d180730276104c380838f0816103c1d38b8312b20ba458f8b8108223c947608b7b08ba0e84582884d0a862e144da891b11ee3ce47a38709139212cc4db85ad1b6126d63fa89cf137a277440587e5104e181c2d686470d7923c65c08b8308160e3c42b87b910622dfc3fb876f101227244db88f1136a3ce43f2870918893b063948b8098872b2c4498b1e8d731c044ac8b810e522dec2098a5515322834621884d10a622d435c82d705b226567cb8f9118ee265245acb810e522dec380841314aa2a6450688b51f2231dc3e68f19046a337461d4c778f121d743c387bb18ee0e3245ac2c71d811ae64268b8510a62e0c3fa895917020ba458f8f71027629541718b0515961ae4449cb81093e088c54b8a0b14a62dd479780f70fca26d44dd8859136e25dc32a89d7116a224c1e98828932b3e444ca86f49f2f08cc760cf870e1d310e5bc82e9163e25645c0872916f63dc452a8a99141a2b2c2e987e5136a26dc4eb8c43170a215c7c887850f1e1e444088b7f00e639fc3238b77027217fa621c2e9163e25645c08f711596174c3f289b3138e2714380841314aa2a6442387c30f721f145c18b7f01363acc3038b77027e310a4acc84b10a221545c18b8502762de41748b1f0e020d7c3f782e3160a1e562d685e116ea2b2c3258c9501ee0cec4eb89b711fa256418f8ec10b2d1c063ca87011f493d4e0f6824e8e030ba458f8b7d02760d7c425885110aa2e145c18b791cd60b8c5ba8b050c9632544eb89b711fa25643f785ad15960cec07b85970e020c7a209c4131ea63e727c9c73517013e2e5bc8b8116ea2f4c7beccbb19293d4e2098a55141a3d4c3ca4c77813604c4039479597c23e6a209c7951f26104a4cac45d0f31221e4d88cc51cfd104e3ca840f1f162e1420982d9059a04ec54b8a0b16fa2f8438f871517022d845bd885110aa39ac1718b8316f22dd458287f5192a275c4ea89d9136e271c4d089a7138a26544cf8c771f2e2dfc3b786cf1d663df43ec874f0c1e221c29a893909893e5e52a8a99141a3d3c0398f910ed6201c3038b7702720e343af86028f2b1e545c08f971f313dc619e8f709f4f26dc4784f979f2e3e9a7d4c1ed0de53e9e3ca8fa597c22e027c7c9c713291e5642a879516c21c7c7c78b7c9f13124c61d479594aa28343ca8b7b0e2a3d4c5be479590962e144288b8306be21545bc87f502762a645068e6b16ea32544ea89c7138a1e541c783a507462024039876b1e511e561af82e3160a39ac5ba82e9163e105c0cf879482772954506879f0276348c7c44fa384661c327d0c15d08353e7e3258f6e9f3b2d8439a8f9b9a462e027ccc73516c13e5e52a8a0d1ea522560fc8f5c91131fd47bf87b1010e22544e088891efa1de43bb805e9f2b114c21d4f9394aa2834386870b04663e1c5b0872b16f630ec21a86f49e9f1e1c3b084f30de13d267a789b282771e7c7c58b850f522df43d18b7f1f2621545c0813b16ea0ba458f82e3160a3cbc565833d1b8203dc4d889d311f23d227c9cf8b14aa28347c78b8110ae1cd43948b6116f61e147c8c6f108a630ea7c7ca55141a0d7c3858f870fde30ec7c6c4930bd53e2e52a8a0d10963e265c08be10e6a3d4c5b04f87890e30ea7c2c0cd023931d6607881a98031fd43d587ad18ea3de46008f7c9b8f371c0434c758fea3de47bf8c749f070a4c1394f818cce20f27bfc611073a202a7bec809100e0e741cd860f00bd3dee15a82b306353de61ea8f778ca220aa63acc0118e9034e069839d05f53cde0ac82fa86df0dbc043413b94aa2a64506879f0f522df4385870d092a124c109820f0136009433481ab0276040c0ce488f80be25ac44746b9882e1abc35c8f370b493dd63fb8f738ede20227b8c2e316093dbe07b833b063e39342cb4f6d9a22255a7b5ce7f1ed323447594f41849a105c1098c3b1e6e124c38585ab031e3d02449c64b0ca6021c44c8893133626fc4628881009e047c09080d3034d08e611c870e9ecf1fd4404486590ca00427b2c6070bf930ae168805f185623a2491c9af124524864e089209ec7) (q (ReplayFast.packedGroup 6 0x25e650e897892ef27d44bb496b940225aa4aeca1512b9026e4f6809a923327b448c4041806201024d7c0351829227615b889c80a300c402840538062014a026c09f0099013e04f804e809b00e4026404f8072013a04dc9e50135007600e809a8037006c04d40198032026a012ca59004926b652a80249357293401249a9948a00924d3ca75004926965308024934729c401249a194f200924cdca6d00492606528802492ff2904012497d947200924bdca69004925e6532802492ef28f4012496b949200924aeca5d0049246651a802481230244012408f811e0092023c04700490116022802480830104012409381260092021c0430049017e48c805e80232464008408792d6021a437c96b10dd22864cd88a0911b266c4464871933621c2435c99b10d5227e4d7889e8aaf26bc2ab4869935e21a2466c9af119922ae4d788aa914b26bc4524885935e221236cc9c10db124ee4e0893a91bb270446e48cb9382232a463c9bf118d236e4df88da923b26dc48e4947938e269205ec9c7017924264e389089237274c4d1489192362242487c91b121d22de48d88b6913325dc44c443392ee10ca4a0c97712b914664d085188517268414541c5934207123f0c9ad0fc124fe4d587e0923b269c3f048e593521f8236cc97b0db1231e4bc86d8914325fc36c489f92fa1b6244dc9810db1155e4a385568a3324fc28c489992821462219c91d08650a2e472828a838b231c0e240bd913e02f2448c8a10179021e44d8086911b2264043405f9122017a445c88b00bd21c6446805e802321c4008486f90de0042435c86b002121a6434801091e30d0c4784c57807a315a5f5cbeb175531de00e8ee098e3011c6c24bdf8fc62f7a430c02d10c10dee421837a987f1ff461f4c6b8d9e358a62fc7371af9316e19e8d3a988b011c63540ff807603fa0d2c0a10349069e05081a681bb00ac06e4c098ffa3022168c0a305a1077e01681de820300ec08040fd807603f2104c03d041111ee01f847a890300fc240447f807e11fa23ec03f08f91136017844c988700bc638444b805e112a227c02f089d14f6052853c809b00a4026404f8052013a06dc02b01b530ee3fa882898671fdc62d4c15851e3d6a4e2c8511ec52276055889c936b214463e492f808e24ba4cfc0371af5265601b8d689207010c6d44549815a152224ec0470939125e02384968937011c24d4499808e1262233c03708cd152e056854a8a8f02b42a34545815a1512073c03301cd03ae01980ea81d300cc07442db81560b6a16fc0ab05bd06be05481ae836702a40d94051808201420dac0a90369014e0208052836302a40d848fd808e3052084c0430211042e021810a821b010c086421d808a0872231c03708c50b7605582dc84430114110421f808a087a234c03708d1119601b846488d700dc23541f7806a07da0fac03503e907ce01a81f291f302a479848f789e636e21e0c037078123c62e080f70fca26c44e988f90639218636386d10da600440ef8861137e232244ec28d05b9224e0b78645074301c41e2413b874204ea380c4950e2504ee5c0870102760f6458f83df170a295454c83db07ba026c1e388931ee22272449c13b17021c041ec8b1f14aa2a641ed83dd01360f1c1718b05067a23c23cac4d30ec11c067d283a18742348a208c71516f50e8609d841117020e841ef8b8514aa2a641ed83dd01360f6458f83c70e023dc43ca8b7910a62e0c3fa88f1112620a4245849513ae2d845ba89b70b7a36c2478c79f1bce1c34245849503f22d845ba831b0b7a082a3cacb81170a1a2442b8795113b224c2458f9891271c2c38787bb03f22dfc18d8e5b1ddd1e563cf87a31bce2dfc2918e568e0310444ac8b808827134c3dd876088230e8409d83df170a295454c83db07ba026c1e38a0d10a22e0c3fa8411105227544e389c50826124461d441394aa2a643858c330a5a1eec5bf8eb30c0e17f45bb441182760f6458f8a5515320f6c1ee809b07be2e141d08851170621545bc84030fde0b8c58284111bce12542f544118916379c3ca43a187423e92206c7e50ba62b2a1d0cb7d0276100c1ec8b1f07be2e141e3885117061ea43fa882913ae26dc47e82e3160a3cac7358b75159608e619d8c4c82770ba452a8a99141a04ec209823916c21c7c5be83a1059a0b5c39a872b17022dec1af87eb081e214442a884b17062de45c2853b081a2dd464a89d91342267c3ec876b0de21bcc1198c3b086a1c3a206c40d012e1f3463b86f304663e24387440d813614b47708c3a874308e45b08f931a4608e45b08f9304722d8438f8b7d0e562dec209813b05d22c7c52a8a99141a0d7c428885510960b8c5c18b79170a2c143fa83a1071e0e941d18073081a2dd464a89d5138e2714404876b0de2115c61d440d94aa2a645068acb00a60cec127824d1206074c38480ed05f216ac47b86471236277441343a190a22e0c4258b8504722d841af885516f20ba43f785ad0a761c7c5be813b14aa2a645068417033e0e845ba864b192a101e6bf869e87430d7c0298f40847308e4449840d080e0b5c1d08b05074e2e0c1748b1f07462a6450683a500e60e3c2088701082604ec6218b7b0fd611745c088f1067a2e144ca852b091a1f347c587870a861be44da81d31139265622e870f047608cc4ca4c4388221ca47cd49999342) (ReplayFast.packedGroup 6 0x32b45ae501997462e1c5848fdf1f6640645e9901316ee2bb45cf8b9d0a9a0d1c80487e5173626c41558cc50b1e3d6441348ef91de26c2811ceb50d3118f63c287611032206c632863ca0332e8c80c8b86a0431ea46c08e5ea0334064584501f9b72407657e901b995a2c0280ccd551f663f7c5bb854d0fd60cdc56780d71f92275c73c8fa7202f15a417e9015887a3a7a7e4cfc916a1404e3c2881910361bc427f863d82de18f2808c21d0046071c636500da01a2de42d88b66a01b16bc2db8b60838b40340e2500f9b720f3419c81ff1abd40365d18fb3170e3f7c5a88fc913ae39643f5833706aa2c8c53a900b879a0c72804c6cf0f5e401e4a3900593aa209a801c52b092d40065b68a09152a3f2a7ffc7a914422ab45ab8fcb177507165d08b09038a2e8a7fec45f16e507160e28b911fef1cdc57541c59f6607145778af70b723fdc4eb8ffb9ab2370455f4ff793ea2a047f6cae51f9639fc57a41c59f6607147f689d71ab23fe47fb8b9e9ff31cdc5d54ff7868e16e43f24ff591b6218c36a825e9fe7116421d4fed9fbe1f7c413879f1fd60d1c5cb8a1515422d442dc8fcb0fca2e744d886cf05562e6c67dccfb0b1d07165768fdf1fda251c2a98555172e284c52d8a9f142a2a845cf85b9068e1f944dc89b1198a20ac41383d1079e1e7c5a88fcb173a1ebc3d88b9b112e21a438681d504b607e40e24fed93aa1cdc7f5cb5b1f8739fc7f64983973219f41b389831fd63f0a7f8c73115d53fbe1e883cf185d3fb65148ab51f962f0a7f5cfb3170e15647ef8ba31426296c50a8aed15422c245d081db16a23f2c5ce86c91f92275c7d38e59123a154c2aa8fe916460f3419c831b063a0be417e81fb01ee0e4c06e886b114d3fa66568b509fcf1fb41aa8ac69fcb0cdc17d4fe390ca22a407e4fe1814a028434f4fcb9fba18e431b8fbf981e338440d49839f7e0f1c7e5898316753f0e7f08aec9307260c3ff8b9915da2e845ce8fc31fc31cc45cf4fc398360b243df8ec507d22d42762caa11d89260e4c18fc317313f6e75a858f09421a627e1cbd316ee2e1c2a68fc3161215345098a5b153e2bb45cf81db068e1f947e389b29f872bbc5d58b0b068e1f944d989471f8620e24c1cd5513062e627e8c44d0023004449244a1886214242b3856501a212842728fda93072ddc5c383c70a9a284c52d8a9f15da2c245d081db18363f8c48d87e1130625244768fe116a215941f2844316460ce47e881fb1df20c6a7f1c6c70d922e6c3dc8b9c9fc3181c40c881d0ed60e3c376856305fd3f0e36386c91f853f2e59d8b771f662e1c7ef854d17462e5c5cc8a1314b62a7c5768b09105616bc0ed89d51f8e0d145674fbf9f7e20f459d8fdf1f962c227efc7fd17453f2e7e58b769fbb206440e83b7181d3f2e7e58b989fb7113448f892710c61b4c23e4fd9879e0c827ebc8ab112d087e175821e9fab36e47e9c94713a93f4617e82f901b203441c7839110d2207444586071f893f3636686cb0d8e00fc2b28deb088e03447e64fcf834a21c4462450f807e143c7e6c47d002224b27e5cfb317462e5c5768b871b262d442a681db0b5e2a7c52d8a131f8e27547e4cdb9195a2c8a7e3ccd10252251c17e82f90d961b3406c80d10722218c6e986091f8b11242b24fc3974e1ee45d44fbf9f7e2e7a7e0c8c103493efe5768fbd8e622e626b0c69b1ac218246174fbb95ca0d1c5804fb99f720d041a38afc9f732b7c19e8ae09f6f1ff459d4fb58ffa3caa7d9cba3172e3ec63258b869f5f19e433d801c8a3f147c29484ba9f5b1cb45724fab944e2eac5378ab315b21a6c34c81a303423e7629c8535185d3e6e5c78b8d0fee1e843a84f9781ee165a7c9cf9315c20d2c5614f9386860d0455f4f9195de173c5734f8b963a36e459a4f89831e06c27c3c2170e253dc65968b451b722f2a7b1c0990a4a3d6e3b489c104e13d363fc87f716853d2602380430b4d3d1e56a871f15913d065628db915853ce6294849c9e631fdc5ce4f2b9e562cca797c3cd16353cae6dc8b1a8eeb2f1c3ba8bb89e4b36e473f8b2a9e331e843a74ee5832a050a770c08d01121a1272bc0351dc936e61e6882a9b6314b43e78681812a1a1233ec681012e19f26d4c093011e1a126c8c7f90fea2d226becd7d1b0b36142e785d515a136165b385d3159135f65d58ad90ba22dba52aca6114a935ee3968737176935a63b7877b1765358e22c84d50afe1d844e086030f0e2f3a69dc013002a0bca63ecba50ba62b4a60ac77b173129e65938a2d15f929d656780f7164529865308b890b822b42538c03708b22932536c57d02da15da4f2c34f0c462792534c7f91675299616d8299051a1d8a530c5b90ba62b3252ec43708aa28f252cc7f91d56201c3bd8b0c94ab2eac5c885bb15b129461ca87f90ef628b45fd8808949b0bcc0218045066929263018a3d148b01bc0a14033806a00cc1884a41808e0114389458d8b1a0c7a51ec76113821e7251cc9bf0ded28d63b186f3137f07444df4a2d83b631e24f2c5f50c4e270403949d389aa133c2fa84650aed271e26a843a93831d841498768937f0a3c0f949b790a63642012ca11004926b650689ac935728144d549a993fa26a24d3ca2d134d269650c89a4934728a44d149a1946226824cdca2513352606504898092ff27e44bf497d93e225f24bdca2112f5))))) (q (q (q (ReplayFast.packedGroup 6 0x27d454087a320a941ce2a68592a0e327d454081dd15e234cc572506f904e364c836c9d71cb227d45408ae51a6632b45788d6715c21c541e6831d06362bcc0fc8c7b15d641ae07b8abea0d3153448e50559dc22bd26a0c39301b20bea5e7c1c506ce2f3c3fe87ff157a2bec5e68b85178e189481f881917961e143988bb8979f07146a08bcf20aa2f32833c01d0032011282acbc915f22e0c82a86470c963f0e7e18b92a0b70bec0a5837289c71d442718758a0ab2e0c57c8bc9068e41544d88cc5104e1e7c82d8bb70e4a1cec5df8b7108be1c34832c6f50de2071c81550639a92237412f837520c302cc095505f8f121bda82dc731179141563f28fed8ba62b6a7e1c7250e762efc77f8b70979f0d9c5e78a31157a2bec5c28bcb0c4a207440c8f1b053e1cc45dc8d330f0a41541de4bcf979e3a045c04f1d834a1a72740c73715d12f3e312894d1fda2f3c1a38ab516b634cc6bd4bcf9fda189440e8819053e25341b3905b1d02191c78e85ff0bfa01940468ab5179e1cc42bf8aa90f0a23da740cfed0c4a20644a6836720be3f0c39890611a661e1474050618c4a25345548fcb1cfe2eca82fc625103a206414f894d15220ef478d816102d6180c2bf852511ee1e1482ecfad16a9416e312881d071e25344eb8fa71f7e2d6c17c8ab51a66076c5da4fed8c4a20741c78819129a0d9c5408af71e363fb44eb8fbf1f763b961db8ce118ca14043018ee50afd3fb6312894d15023c6c3238fec9f7f3e9c6ac82fb0fca032c2d6857a9a8307146a08b83179a3efc3258dd717253efe57c8fbf204a2e0c4eb8e591bae2e4c5ae8cad165e0f3418e80f715b53efe1a28ada9a830d9c6a08abd207e2e126a0cd411f7e2ba282cc2af1919415e1aa84189e37207478d88189f7f283454c872d16f634cc5a64ee19fba18a43158fbe9a830d9c312881d10320a7c81f80651dc2399c6a08bcf1ba940fe312881d10320a7c4a68f1d207e1e143c7807320ab05840b586030afe414629288f69dc3189440e8819053e0e3c1b38061153a3b841de85ff1c0e04946c6904f8c7a0dca81fc625103a206414f894d1e3a40fc0b5807318ca180c772c0c11dc940fe14f8625129a15ec2bf85e70a02119403984371c45350614f838f129a176c73385770fda032c0b58501066e0ef403982fb1c0e35020e2cb09038a2e5a6d9cdb30fc9260e3d18c088c7b243c4ee44818f522e9a0e2cba3130607147ef8aed09020d1c31e86510c9e2ddc5098a5b153e2e8439885c517321f944d989b1137633440948cc51d6a413c5ff88971b8e230481f904b209a370c2b2856701b230b427281a50d41413630686091859412e1a39028a07f2ddc2e28a9f14b6284c1a3854f0aa221a40ea82fd05f2036406b855d072206946168fc98a721a8231ecaed068e2ddc2e287e513623314413873117322e843cf863d1cfe2e72240cba10b063f7c81f8fc90ca2193c5bb8a1314b62a7c5cf904b1732413c5ff88971b8e2484455892b159e171c1a280d7209a41448208dc303b225244a78953123624d443e82fb0726374c3f485e116ca012c222853709521c9c2188480a0a71ea4604505181ae0d142e3868f0c1a18246e9839103b20c0447688f51236337c6b885691a2e10ac226504d8ca2153c2a8904d14b6284c43281d51a922a7c2c185c7068a035c17e87e911da23d42f08ca519be35c45b2856d1a2e012c22281a3023e30b4095810107223c8a827c3cf10521e7c3d9863d1739413654f8a5b14261a2c347855d0c1a18246fe904f159d37f60ea81d91bf9412e0ed904b209a4104567504da0961a2c3478acf03b62a7c52d8a13068a035c7e388b12099412e8288acf03b6171c1a280d705fa23d466f856d088e412a828c68b0d1e157456781db209f0d1417e88f51ae2413668b904b9a022d927e4cfdf1f922e7a824ccd50ad90dae1b582faa0830d1466bc0d719ae370a81fcb9f13ae40fc5bb8a9f14b6284c7d388b31cf21fa43f585ad0bc20cdc5678b6501ae0bf417d8d1703aa07641c9868f1b8615b482184451ba540fe5bb903f17322a7c52d8a1313b63ad44eb8fa71cf21fa42d685e1159e2d941a280d705fa0bec0e981d503b20e4c8208dd32086411e2b49045887a1bd2821c54f0aa2218a820c6091c4d40fe3f485e1207b1ccc5b2503b8a76174434c4dc38b8e370a81cc0d7157d3ef632380ed18e5260e5768983038a3ef46eb8b9ea04f2aac5338c2e9307260c3239027038a2bb45cf90351dfe1c945cd50358e762d924c1cba3204e260c7fccff915dd260e81381c517422c244c190318e3a2e7a800c7911035389e29b869898a7074c37949839fbe389c4c19037206a1cdc7c849838b5a3b345de8af3155a260c2e7834713ae2dac7d3845f0aee15f478780cb0f22314c17e4e279c4e275c6ac9001206240de77f8c991b0614b40cc8682a06340c481acaf720671ce45b750318fca37041a38abea0032ef45798feb868e1f92713cfdf104e3fac3cf89831b06389c39a9000a05f10f4816c6f50de240ae14e81f29c4f3f7c7135001a0022d2a814c39103b20be2813cdd70389362e3c28d8b1e1e206280ccb4b06aa2c727ffc53b16d9362e3c8881b05360a4437b87630ece11642938d8a9307209c73f8ffe838b260c0e2901917413f6e2d7854d13ae276c73c88791fb62472812cdb9165e) (ReplayFast.packedGroup 6 0x4a46a0890919a207540168fc7121233440ec81d503b600b4304904d1bfa223c5ff89470f661edc157889b08560dc417b856893d727ac04e8d33154d3f1e847886b0a9e1594215894690d721ac43488bf112e04ac84c498594522ad46998bb48abf29fc54089f313ea28ec57b8d330b8a2bc43f289b3130a04a482a82fd1f8e1f7c2af86ed0ed6348282aca8113ea34cc5788a3b13e629fc83881d720aa421284cc2af06ed421e0eb87e5136604a46a08909211e426417b9086a1331f944d98cd11b6615b482184491ba5425e6e38bff1ba64134224856ca10b17143f289b3025235044d88cc519a2209c41486510c9e0f3c7facdc7112e2ffc6e9904d0882423c4344fad804e2b947d68ff50c8e19443278b5b15222a3c52585c5212e209439890850fca26cc0948d411212206c40c838f0c0e0dcc1b8908f20b1425e2e287e5136604a48148d4119a2280c5258a8f10520f3c6e3889717fe374c8268441211e21a40ea9083a1060bf2847c55101a236ca220c54f08821592845ca6f1566422c4768c1d194a0c747eb80b706e5422e6a082fb01a229bc5598fd7211623ea7ebc31d1ef63f5c07f508d8b8a2b62845c909210f0dcc82c8370a0eb10f437b4ff59f5a20ac1e883cf16b62a445478a4b140617143f289b3137604a475a8d412052358483e81a501ae3fd483a82faa0fb23044618dc7209a415e28686989feb280c5258a8f01ae0bf40ea908e9f5b275c6ac8b5b1a8f17143f240279b26415c6a38ff51f5a422c328864f0c962094013872d210d009e40d881920fa0e3c1da8607022a23b461a8c1d194a009c4f189eb06e60dc4157888d112e22b484b831d063602dc07f81fb10d2153c820508ba11642348435095995a3c92846c72d20ad422e40d8819071e0ed408a82f9186a23b46628db9212d3eb682b8d471fea0d9c8468fad0c8e209484590991216425440e838f06e6427609285fea12b18ac84e508b86ce206c40c862b077a0a443cf87a30ec62d627d6c367211a415c7fa908b2132275c7d6909516a942765028c0f1c0d42667d382f920eb0e3c83a881ca1170d9c40d8819071e181c31582f9077a23b447a8279198a3ad441583d1079e2b1c5018a4b151e171c34d869903463e727fac1d303b63fd4843908a9feb3fd40ec81d503b600b41b390990c8e4234842909ca11b01840318115077a2072842d08d210a1e4461a8f1aa10b423478d862b210942760ed81d30de62d5284dc7a916ad42665478a4b16aa2b1c84790958f0a424e73f8b58a11f206c40c838f0c0e171c06b82fb11ea337c75a8dc30ada1a6c34c9043034613946e94ff583b63fd44eb8fa720fa421e846908715521e143d18ab0a11b28743c287a31449421e6928d33210b303c83dc7a317653fd60ed8b55210a1e14703c7a316b1351e82b8ff50c8e1944327864b20f6351c4148c09078e0f3c8438e07211a423c84988f51ae2425484bccad13f942568478f1b0c0e205c61a8299083210741aa9091033e290c54385c701ae410408e888d0aa222b4080509385f20bf41c780d7103a424420c829913e230d2848c3551585423e40d881920fa0ed430388f5186a337c0098015002e28444fe83550fda16b42f089f11302035c76f508790520f3c6048a0515222a3c5258b4f111a2b1c4568f1b0b8e035c30382fd208223d42a88d710202047c0258d011695351e4eb8fa705f20e3c40e881b022a41d43968d47210d41ee7fa864f0ca2191c82b802d03b607540ec907b105230248478e072119423e41483cf140a2a445478a4b16aa225c5ff904d1e3630d43c8881b071e2b1c06b82fb11ea337c6e1854f0aa221a283dd05703b63fd4325864713aa242483d8d47210e045440e838f0bfe049470383729a4b18ac6924d47942234046a350879a662e2c83fcd011acd41f640d8819071e0ed408a82fb186a035c4f8507ba10a281454890751e353fd682b882713ae3e9c814907d1fea0be417e838f01ae207440d811520fe41d27fac3d1104e020403d807513ae3e9c8148d41193e276c75a89d5121239640ed81d5210e41ec40e838f05f60dcc1b880d101ae05d40be831d1fea1a6c2d68fe7151241e27fac6090aba374c7fa891ca0f7076c41389d71cb2045483d508b90320454845508783aa076c03d807513ae3e9c8148d41193e276c75a89d512122a445aa908520ea1e1440e8b59071e41bc17d837301a205d4434888b0c1214e434e507da0ae41f41e690871c0e1cb4846ccad20f1422e40d8819076a30d401b90898df22872843c3cf104e275c7d38d411522421c17c838f103a41d440d508794962a3c4eb8fa7193e276476a90850ed63e74115c22b0fb142164eb8fa710360e3c17d908381ae2b1a83ed057104e275c4ea89091f4e350464f9083071e0be417d837303b6075406880d7025622f445f88b911820694842907d146604545548869103241bc3c28ab0a10b276c75a8a8f10e218246aa869aa107415c41389d71f4e207440d811520ea41f417e80d720ff1cb483f9081806a00dc69a507f9a662b4a83ec9d71cb2076c83dc227195a0c6c83ccb2713fa34ca83bc5e1097941d65028c350f221cb45aa506f8a9e1b5448e50579b2641d482b506d84ca1d8a82bca8113ea41bc3238f1b186a18a45728ce110360a64836882918120f1c82b8ae0a0df41bc83acae520ab)) (q (ReplayFast.packedGroup 6 0x297c50b8aa321c624165a98339120943964e489c31f4e2474652837306e2070c3a6825f00ba076409580d105fd438e1ca90df1a9a43864eb89d51f4e34444848d4120523aac1b9861321b622e46e950df872a22346e388bf21be3aac40486130c2a374c653d02904fe329c47650df9392270c7d38ca521b60dca869caef072a2eac1a390cf136626c46888909198a20241b888290ed61d0c128879f0ec62ea2867d0cf1755432e1ca860b1d5627244e18fa7194a33141b98371105220ac15786510c9e435c86585ad0b8e434c53f8a3b111a22fc48a90daa1a716b44e4839521a60ce486850d3855e3e9c17c902905f6436c0ea855b117e2474470874d04bd432e3058eab13863314415864f0ca220a41ca8ca506e20abc1b989cd1d6a27247d38e7911763f9c8658a7f147622345ff88bf0256036417f8567037642da865ce791fce20ac327865110520abc7d390cb068a29ec51b90d2a1bb036417f50d3911a2ffc45f90d2a19739e47f3882b0ca220a41578fa705f2350481482fb03aa035c86550d78c9e19443058eab1392356486b8af720e2351a86bd0d70b8a427a86dcd4105f64366068812aa1af182c75589c91f4e39e41ca88bb1a6e0d1c5378ab317fe35247f390d38256036417f85671ff7075485b4fe78aa203442b34d378c163aac4e48e791176273475a89c3198a35647d383951a8e0be46a0902905f629bc55981d501a2415a1a6c367004e36441e68ffb069a2d4c482ccad164921ee3298d36894f194c43d87b4869b0f3c1e683d1072a182c75589c91386273473c88b31f4e32946628eb521a62b8486a811b0b5a171c7f3411b95ca2b841aa8a3b13e629fc3f184411b8e2ffc44b89051a9222ac1a680d71b860bfc2b68deb0aa242dc575810103760dd40958e6b03462b9c35084a70235435681c82faa1a7434c1a28ac721a60d141e68cad1585434e3058eab139a3ad44e18cc513923e9c73c83cf079a0f441ca8c9f05f2350481482fb03aa034406b90cb0b5a43467f38ac2a19729ec51b90569ff7432c5778af70c1617147558ffb1391432e1e783d12196297c50b8aa317560d1c86690cf8fca173456850cd868e0e544d989b11a2204a44848eab1012412c17c8d4105f613bc0ea80d10aba374c4458869123622e446d86d50256097c1ba50cb9ac242f63058eab139235647d3839505f6035c6a38ad8a0af0714220c64f20ad07166e3844117fd009e0e2802721793b963128819103a3b9478d50bd962a2b7c85e872d161943267ce8698a18f1ea458750c58f462c4285ec9f9150a42f2861c81d10361e4461a50c185361bca85fc3cd203942f66998b00a17717146e38bff209a42ec85b8db2a177035406784419ba6110443250ad8d9a1b2c4324bcf8c9641ca013c1c5004e2eb45778bcf16a5421617d80d715a12f3e5528a191a661cb45d2486b8f462ea2013cbcf004e2be45e68adb16ba42145e480d7068a1ff45158ab714e621ac17d88ed11ea32946628cdf215a07540ec90250ca2193c85c8bff079e0dc41578828a17341346e190b78a9e154443250ad81ae0d148428bc910d60bec47a8d7111da331465285c70ffa2adc53990ad06e60dc46c6882b105206041578b930c8e193c5ff8d492162345c08e8b7101da17842d250b18302068c347812b0aa24102823c0b7020121ae06b83450b8e1ff41c990b1215a32b4597886b1726192c2a68f551b1921ae0ed8bb703a61ff45158ab714e615643f485e116e221ac85b882913ae39e482350b78f3e42d43d48bbea16b1c2c2498c6c90d7153c2a88dfd10d6182422289490ad942ce0ff8de8a1630d1406b82fd11ea337c4768cc5183a0e441c985c70ffa28ac55b8a73215a20ac41486510c9e32b4597831d06363dec07781fb1b8e2ffc44b88691ba64134220508581ae0d142e387fd14562adc5398dc1136604a46a0902905fa075417b908507a20f3c3d58ff4a15f07341384fd987a23f6267ac8fb13aa0c7441580ed19e921ae3fe8c1d194a331418d882b10523de40fd864f10d542b61e690ab995a2cba854c5c50fca26cc09490291a8226ec75a89b1198a1ff40ea82f7210a0f441e788250565009e5e781c5004e1ff43ff8a31157a2f1c7708b5ea1431e143794027804e4282853c54d172942868508afaa14b334c6f550a196be2af45188d3320fb1cb45dc4fc985f63eb606b8adc85531cec5b94027804e0aa47d68a8113ea2bdc7e48fbaa0e30d2455f4fc99a663f1e3948af09f5b0aa40138d61868e30c61a28ad88abf086424a90668553009c7d6855f20e242842e287e5136626c44dd8129198a3ad464f8d4120520bf406b873113d63f1c02683d1079e0acc32782a88567171483e81a51ac101362e287e5136604a417e80d701a240a46a08c9f13763ad44d88cc5137230c4484882910561944327804d0553371c5ff88c11ba64134118c1a51f91013615482af056608c41bb812b0e7622f4442804ca147094c1ba46dd8ad21b7448d50a18e5a261284fc5c715b142661578c2ea0e300b40ed81d503b226142e287e5136626c44dd8cd10252331475a8d4113d63f1c84282f7104a0f441e78d6120fa069406b8ff50a1a1ed43d886990c1237f44479055928e15a4215889a9feb17143f289b319a23fd27e3c9e3146634cc53142f78b8a1f944d88cc51056193c32888291366) (ReplayFast.packedGroup 6 0x3dfc4e489c31f4e329482d50f7952e282c1ca90f71056275c4ea8fa71cb23444484831d1d560dcc0be860f21cd43de5298a971416411c56550eb995a2d32865cf7f17f6034a823c64f0ca20e547c289c913863e9c6528cc505f60dcc1b88829019a41627c2c64f0ca20e5475588090c1e329c6168bff0f5a20a44eb89d51f4e24248738372881b2a5c5058b81068e1034454c395136626c46888129121233147558f7f06e620ac307865121cd02d61b380271b220f3405a8ae115ca22a46568af69c4f273475a869a93bb183c71348a9a0e2241207ec8a911862ffc0d289dc8173165c2c780b901f9241651d89f314fe0f3c1e88395157e174c3f289b3136226ec6888129121233146b88eab1efe202417c860f050e226461690eb104d02d61a68367004e364405a8d9312093c2e06582fe93bb1a7c78585090aaa03f42cb4905804e0d9c6c8834d1ac202d237ec7af17791a5e0ec82fe8d2b032c116c22d05fd02d62378d55016914665258a43149e08be1aa8d44816b0f3405a8a8f195a2a1a05ac3cd0dfa02d41178a4b195a290a117c3951f4e0bec06680d305f207548148c9f079e0f4411789cb138627344cc8ca5198a3ad426088270a32439c6e9837511b61a546e34519879e0f4430790c889830f3c1e883950c9e209444b8bff10d230b483184c10eee1b543a7422f872a3e9c17d80cd01a640a417c8c9f079e0f341e88eab1012183c8738dd3184a371c327822f06ea243c4ee8d1e845f3e9c64f80d30c1e374c6e3864f11b621c445681d511661d0c12f891d11121d242a9842f104e04044ec85190d2e08bc09040b59f4e0e5417d83cd016a273475a8a37120a18440a8869b0c962b2c8688d578bb62b32482c0b5139a3ad44e18cc51f4e40a464f83cf07a2241432784410a1a183c7e7869e920b3e9c8148c9f111a2ffc4628c2d034a183c3a3cf9d0d4102d61ca8fa705f2075417d9029193e0f3c1e88eab1efe202430790e71ba630b443888db1186229c0d280dd000a02d46e3891d0c9e1d0c1ba890d121e3ad44ee8d568e871d1c12f46fd921627244eb8eab0c0e11fc47688f5055635c43a186fd007e00ec01c8a53023e0484065868f1cce165c52b46fd80023aac307839510123dfc44c86fc800300ac0148001023d1bf641387ab079e0f444468bff117e1bf244cc3cf079a0f44327864b0d1e22345ff8d6d117e22b4616827f06ea04ac8238f848e8728dc23f88ed13923aac3078607072a20247bf89d712160f3c1e890cb0e86241441389ef0dfb3aac307839510123dfc1e783d1185a222413f878306ea04ac05d800b001a246c37e86d88e870f3c1e883950c8e193c5ff89ef21f111fe4e48eab0c1e181c1ca88091efe275c48583cf07a2327c17c902905f643dc87381d51ba6032c529837511b6399c12f8a570e863252237c47f139235642378ab30fca174c53d446f872a11fc4e48fa705f6032c51689cd1d6a270c6628ca5139626646ac893308de1cdc44c4d8588be1be244cc5ad17022ed42be845f1af91a563d8825e88df1f9423780d315b111be3f2839505f2075417d9029193e1a54303860f08dd1a5653783cf07a20e54220889717fe30b483187771cfe29bc4128ad9019a21a436a84c10e9d11fe1e783d1072a3aac7bf88090c0e183c87d8d851f4e24cc6ac8c9f05f240a417d8a2d03aa30b44478871019624a4453846f0b5a1a2c34a87450ba6037400680b5123a001423f8bfe8e8b15ec5c0447f8b72173c392847f113622243a288271132276a237d0fb193e40a41ca82fb019630b451683cf07a21f945c08a6f176a2ffc2bf843d08be2dbc2998ad9019a012c612846f095143ee1ca8ab3152e1cc455390fb0b5a173c87a8a92a1f71f944d9812905f6032c2bf845f0e762a4a6c2cd8521f600ac0148a270002327c2e990fd91ea35c408f50fb9b0a275c4858eab0c1e0e544048f7f079e0f4487d803b000e00e453785d30fca26cc4dd81291ae240a48738121111e0dd434788e3104e1d0c12f50fb9b0a275c1ca8eab1efe0f3c1e890fb0c1e181c40485ad0ba61a2c52a8d7d1702209c87a879f176a1e0c6168bff0f6a360c5de50fba1ee21f44de89d712160e54404876b1d56183c3038f7f079e0f341e883670fca2e045148b2d21f6209c3cf8889178643f413c8783176a358c3b182eb05da024413850fd93ae209c876c3cf07a243b287dc3cf07a20e54323864f17fe43e6616827f213a0dd287bc9d712163aac3078f7f079e0f441ca82f92052439c0ea8c2d111e0dd45ff88e30c9e097c44488269b0b3aac30786071efe2b645658a3713de1cc456990f10b5a43d46c250f1879e0f4487850f588be15da612c2f92052075461250f38aaa02dc2c950f18fca26cc0949029185a2ffc3278904a1df11642bb50ed985a43ae3d58bfea1cf40a417d8871016622fc095490593ae25cc461890517fd412e672904aa197275c4b988bf11722234460864f120b14340d2869e869b009c1a68baf15f62414842c34515b93f260bc869a920b182c75589c91f4e0e547e4434d804e0d9c6c8834d21962bbc482908521c30d145685085872a4384415908513ad43861ca818106e6242c842cfa7210924168698aef21ce24145518a17072a43a48708828a1d30e5415783711216243c7d389cf05f228b440481d31d5e2e92873d0d315de))) (q (q (ReplayFast.packedGroup 6 0x33144e48e79079e0f4452d8a9f1aaa415a0bacb77079e0f4469b85c5173d00260048afb210a0d340048b8515f62aec5178baf004e0e541b38d910852416c0ba8bcb044e23b447a887d194a35c44e7837306e23aac404827f0c1e21c445f80b715ba1fa42d685e716e6012c090811f0342418205bc17d016e04aa113cb8502ea2f2c1b38d9120b62aec53b8a2f072a0be481482fb03aa10cc4e489c3139a39646528eb506e60dc40598add044e223c8738c2516be238c040817d04be0c7436a8b31123a0d542a98d0f0fd910ce1ca82fb01960d9c6c8905b157629dc5178eab1012181c3078e670af615fc5ca85ad0bce10f456e8b73019a012c612855308e237dc814888f11c60be40ea837306e2439c04081810e86261a0bacb850e622ee40ba887d139e26f475587e50c0e25820bacb85072a1cc45dc82fb019605d475589c91ab2329c3f24175872a0bec0659029170a1cc45dc83671b22416c55d8a2f0c0e183c7df857b0afe222c48585ad08be22941b987e516e6439c05989bb02fa05d406e8d7100960482214c34d00122e1457d8baf004e0e541b38d9105522f2c21489c9138627347d38e59194a3ad417c82fb15ba089c8658432844f183c11344339f4e0bec56e80cd15f60be40ea9029157629dc5178749111e30941ba88e3055a097c36a891d0aa6375c5ca4227970a1fa42d685e716e614dc350810f16be089c656831f166110a65c28afb05522f2c1ca83671b223aac7bf88090c1e10cc47988ed11ea24d41558d710efe2e1455d8a77145e30b4445892315ba1fa42d68d0f0bce2dcc02590e908520f245af8cad166110a67fe8bff08e641642c786e70852113a874c18302f2048282cc53308e612a27fec1870c922ffa219c607157629dc51782f920520bec0ea888f0196238c733857b0afe2e542d685e7087a2b745b980cd009630942a9847108661d241ba8df7921624cc43c84a90d1a163a3a4c17f21cd10ce156825f0e861d24219893e85532e141ca873117720aa44e48fa71ab20bec3f280cb194f16b42e78ffd0af90aa63988bb9170a3aac30382a910fa26f43f289618b5a173c87a8b7285530e545c2873117720bec065857f08be0aa2004c34d06ce009c6c8800915de25848708c8d9546285c52f839517da27244e18fa7194a331417d8373105220ac6a6814b016643a40c08c8c97db0e54755880909de329c450814f02b20dcc17d8fa7121525868708b53079a2c941e880b5195a2eaa450c61710e2258a05acb79072a1cc45d280b513923e9c6ac82fb0fca032c2d6873b17da15f205acb79072a1cc45d28aa3142e3aac40486071f7e242c05a815905f621f44de87e50b5a1cec87a8b66816b13bc1ca861712c225944b188b900be40a413f877911da0dd4095800b001a02ec39288a1123500261a68027072a0d9c6c880b500122ba453f89f31bee416441589d713aa3e9c68889091d563dfc404837306e2183c13f888b114a23348758af7157e0cec5729103995a2b82875c34921d543fe00d8976a1d709fc87f80dd05fe06ec87550ff801602cc17f90eb8dd2077a82cc3370c962bac8388cf915ed37de4f98a7f072a416c82c882b13ae27547d38d1112120be417d8eab06e60dc413d81bb0166183c445888f10e2233447188bf03be04ac6fb90998102097a82cd05b147629fc1ca86510c9e42644e489c31f4e329466282fb06e60dc441480b320b142663258aeb0c9e194482d8a3b13e629fc1ca8eab1012183c34585570fca375c57b4557936626c40948909198a0be41b88829050e4262004c39506ce36448758009066e0d1c1a285571056275c4ea89db1f4e21e44848eb506e60dc4688839506ce36447558f7f1012183c13f8ad9146e1fb4879c5ad1aae3f844f7888b10e2229445f90f2a1f30bfc05980dca1ef006c4d145578c962b646ab87ec801343ac1ca905b1e7a3e144e489c31f4e32946628c9f05f240a417d837306e23634414882b03aa02cc1578651025622f445f88a511c2037412f874d123a155c00490471bae2a6a7c2d05b072a3aac40486070c1e329c002882b13ae27544ed8fa712123ad464f82f905f60dcc1b881d5019615ec2d68fe11ceb223c87f4e2f8d26327c71789fa800b3aac347868b0c96191c303839521f2001404f8a9b1cce31cc53d80cb01da39d409040059d561a3c3458651072a2024653860f20b63e144388005007600e445f812b146e0dcc09088b31215416e1ca905a9e7b0e5479e90f71392270c7d38d59194a331464f82f920520bec1b983711b1a20a441581d501660abc328812b117a22fc45288e101ba097c3a6891d0aae00248238ab321f7174c6e050f7872a3aac40486070c1e329c87d90f7220943fe87388e3220543de75590f70d16289c62dcc5b13f53cf61ca831321fe27244e188b31f4e32946628c9f05f240a417d837306e23634414882b03aa02cc1578651025622f445f88a51156238406e810104be1d3448e85570012411c050809f1e7a2aca87fc3951d562024303860f194e43ec87f91059056275c4ea8fa71212327c17c837306e2374c0ea90e711b6440e04091018ede097a87fceab072a1a2c34790f721f335b44f750f79d561a2c4548f850fca29ba875c40d21ee0ce48758b1ea1e743cc06e812b05fe05f40ea85970b2610bc43450f7872a43ac58f90f720b7) (ReplayFast.packedGroup 6 0x1361a385c51fd626cc0948c9f009908c61a38feb136604a464f89bb1d6a356432786510ffa0f341e78a431b8e43c44608230887f1ff421f8fe910560f441e7901f14fe27cc51d8af715d20d242e28dc101ae26cc4dd81291d6a350417d869907223e7280fc7fd10560f3c1e883451f56282c54b8a531702174c6e08747136626ec0948eb51bb643227d5c3450ffa20ac1e783d1104e171c06b9057203e289c53787ab1ffa35247d5839103b240a482088ed0aa242dc652825306ea01740954fab94de289c1a285c701ae415c7d589731cf23e9c85c81d505f9407e1a285c701ae415c3fe8dc119aa26ec75a84409fd31ff4328864f1fd22be453f89f314762bdc57483490b8a370406b89b3137233440948ed50ada350417d82fd087a0e440e9901f10521e8c8438af515e2412e3c286f6a03f193c32883cf104a3ff46e38f9d185a239c27682d10fb13fa67f4901c9bb70e4c6ed4fe9868a193c32887fd0b8e035c82b901f105201f45e48a2714de1eb417b8e791f4e3f9c8148d4105fa07540e242f78ffa191c1a285c701ae415c03e8a2714522ad4537890b0ca2193c5ff904b0f3e1ea43d18bc305ee051c1c98c0f1fd20dc217bcbc314de0d142e380d720ae2ffc6a489731216289c7ce86a105ee0bf485888f506ee337c12890970ec61e145da42f791ba35240ed81d504be42dc85c8377129204ac48d800d0db101f606b85c7068a193c32887fd1b8233544d9807d02520bdc17e5057814a028404f86a1024622cc4b9501f879e193c3288cd5203e2f227fdce791f4e370c7fd82fca03f191c328864f079e33543258b9106ce407a825c2790722076461a90410bfe42dc09290a2a03f407c0838c5f1a1a2ad45148721177a1c2c70e870f058e149c833501f98be16aa66ac0d70b8e0d146e08747136626ec66881291ae2327c17e81d5217600ec01c811e887f2afc21f8cd5203b1cdc5c04cd5a11a40745598cd51fc140767df8ad8a0370dd47f4c2510ec53efe3fe882b07a20d1c3a387b71fd626cc4dd81291d6a327c34d8699034a230c29c8c2c887f2b2c846843f1f7e02940508ab31d771a8466acd091fd510fe846843f19aa02940508eba9f7f2b64402c9ef146e01361a387fd2152013221fd08d19aa201421f4cd59ab23fac56c480595b21ede1a387e518ba350221fc973087e423456c8747868e412a21fd08d087e00bc0158a270ada0d1c66a8c9e887f10fc261c73714dd10fe1e7864f0ca2371c4608027834a1d1a004c009004e0d9c6c88b17087e2c145418a3f13ee2c2c56f87b71fd2275c4ea89db1cb234444848f8f1d6a3efc307861120362bf41e68fc1185a374c45c88db15820cfc18e831b01e603bc05b81fb03fa0dcc1bb886317fe201412f86d50f62130c3a74ffd87a20f3c5ff4fbf9a22202c1c78b011f7e2b046eb8b070b761a6c0cf8ffd195a2bf419f8c4c9ffb0f1c1e6841b06aa2bf27f4c009004e0d9c6c88b17087e2c143db8b0b203e192c6eb8b069f7f191c3258b070bb631cc3f680ed066e2c041aa900b15f91ede0048b0b15be2c4c3db89d71ab22b041a589bd8ba61f923dbc0091626009c1b38d91162e10fc5828a83147e27dc5858adf15820d2c2e987e5136626ec6ac8d111d6a1edc415815307a20f3c274860f137a2c5c6c88d1e9aab03840b844e990560f3c1e8880b100e1a64220839709d230ba3dbcadf0696174c3f289b3121234445418a3f13ee191c328864f0c962c1c6aa860f0c223efc41487b717fe30b47e0c397101209fc1b847b78f6e2c3c39d8eff16053efe5418a3f13ee0f3c4decbff185a0e5c4de88089aab2b7c1a585d30fca26cc6888d549bef03b42d24d55900e26f63b587310e762c346cb8b02887f26f45898adf087e2b0419f901c937b10fc56f896186962b0221fcb0b0c162a0c51f89f715be258458990bf137a27244e18d111cf239646628d8d105220ac6a68b070ca22b042e38b01195a2bf418e831b19ea3dec07781fb0bc22ffc44b90b710d22c0c21f8564937b2c2c56f8961162642fc3058a83147e27dc4058807072e0e6456085c7137a20ac4eb89db1cf2396475a869b0d3213a46e9901b15fa0c7418d810f03f6410c2b34d37950a006400e801b12fd26f65858adf12c22c4c56085c70c16202c1cc8397100e42fc5418a3f13ee1944327901b15fa26f441489d71cf2396418e831b01de07ec0fe81c4937b2c2c32786510ed62a0c51f89f70f3e1eb45ff8c2d0f021ddc5868a3516212586585860b150628fc4fb8d470b8a26cc4d889bb1a22331475a880b100e11041cb8399137a20a441586510f5a2582653c31b15f926f65418a3f13ee0f441e7896197fe1df4616417d8e4a2c3a004c00902fa2e8a454c10f0d3505f6004817d15d91b9e6888eaa82fb05f41a28009159d14de3058b7682fb0024576800902fa2e5a227c45f0de905f60048367004e36440be844f14262a7c4548537173e2a7c52d8a1320b605f45679047105627546888f848a6f1f942dc85cf0e4a2e1c5b290371735113e1e6834d1fd22c8a219cfe108821a6c214cdc702a23f021a6c737173d05f61ca817d1426296c54f8b770c163aac4e18ca5198a0dc4414882b1a9a0abc32890de82fb05d40be8b76844f1ea45be417d872a182c75589c91f4e327c17c8d4120520bec0ea80d10c163aac4e68eb51386)) (q (ReplayFast.packedGroup 6 0x275c72c8b5d15b60d146b18b2f063a0c6c07680f703fe2e4c5df8c991f213f5e4b3831a9ac70d546b14fab8ffa36345c9882b0c8e20a43d48bbf1dfe3e4639c8b70920b1894004804d10a2241279ec7471ccd1a5e1c886969493002402683cd14922d7405a8d638e7235145b84a4990a21894482c7390e5a2d2c5aa86e98bce43d22abce67081b1d1c2ff428b8a461362118cd6309aa29240bacfab0bf902d61aa8851165d013605a8af7009a30c45d58af7072a1ff411881751702182c75589c3194a33141b9837110521034415423197562bdc1188b9e816b01343fe828b14be285c5518aef068e02d45bc90cf21a60f441e790cc816b15641a387fd191a0f4405a428b851611be1a39070881b0abc86b428b809a0e543fe834d081a275c4ea8fa71ab2344463c87e51012074c374876b05162ba47c88d8515e11036026828b147627cc53f87fd120a20ac6a68651081a43ec55f440d8ffa416c1ca89b31a223aac404860f0aad0a2e026834d0ffa0a2c0ba840c869b182c6a38d131d5505d63fe8175217a11ba145c04d069a08c62ac87fd08de416c2ac87fd08de3cf2026cff9009a08c457b8c3105153aee4df876685170134145823115ee2e044eb8fa71a822b645598a6f144e275c7d38e7901ae171c17e81d303b62ed48228dfd8ada15a43048dfc851701344eb8fa706ce3aec323864b1fae2bdc5e48b9f17222b641a2828b0bb240ca7ebc23100993f0e5e186c917693aee026823115b201341188af713ae39643fe83451f863aec59683cd201e0c745de80ed193240ca7e1c04d04622bdc1a289d71cb22e4475d8b2d1e3b0f346264ebb95ee1ce46bd8b6f08be0bde37a86f105d640aa118c9d71ab243ec118404d809a0bdc5d68aef1d76191c78e8b969ee3012c68b8121019a040278ecbab0c4a17fc3a3857f0e622e9422f873b16cd3aee3fe8db9104e2c943cf8e7f0f522ea45d38a1906ce3aec7e18b9685ef013417b8f1d17920d9c3fe8f71104e1ea45de8e7f178628a43cf8ebb173e3f0e31285fd05da0bac26a8a409d773aec7e1867c9d770bb41758ebb14813c7678e88570011321e0fc8c869f870bb41758f3714813efe3a386029e3b0bdc02687371e393eae0ca86029e3b1ff473f8af5104e1ea45798db915c21e7c1b38f1d15da18942fe85ff09aa032417589769e3b3c7433e82ed05d625dc79bc4930e153c7617682eb12ee3aee26a8769138209c46cdc21b0e1933567ce8f1c98bf069444688c493c30bb417584d51355226610d87128e8f057c06080e685ef013417b874715ed1ede0948cf48e8f191c3258b910e72317c5b785d90b450bde3258647009a0bdc7e18af885ef08c41a485d30fca26cc094864b0c8e01341b3873715da2bac14585d905671cd4573428b8c4a25342bb857b0bfe17f4065815f0182050c21b84f305f6025c044838f09b2303c40f42318e6e2afa026c04d1ff101f639b8aee809b08c40268aed00fa2ddc7d58b9f0c1a182444c407d96ee1ff4415807d0c1a18245098a5b153e2e7c1a385c51fd63564878407d973e17147f58fbf13763ad47f0404d8ca2193c5098a5b153e2bb45bb8b9f0b8a01f43a38feb0f6e01344dd83cf1ffa3ad4446904d118a009a118c7fd04620bdc415882707a20f3c1458a7f13e628ec57b8ae90b8a1eac5ff8d49209a2afc1a48dc118ba0e443f282f921b626cc13d890906e90a2e159828b20391b763c2881e85170d143fe882b079e0f4441385c70c1a182406b88991792289c5378ab31cfe1eac5e18bff209a0e440ec82cf205223cc47688f519be1b743e8828a8dbb29bc513879f04a2094c3b190b70f0a1b745da489981ae171c1a287fd10560f3c1e888271b821d1c4d989bb19a204a475a8c9f05fa3f840ed81d519aa223c03f87b50f6237f482a42b385664072402c3931e6d10fe0d28f9d0d3d0ace3068ad90ffa20ac1e783d1068e17143a38feb136626ec0948eb5193e3f8451b82b285ef181c3fe86470ca2193c34582f714fe27cc51d8af715d217fc0928abf0692370406b89b30252242417d8391209a3ff4414837706e609f4157904d17fd0bde17b901d068a1a2c34780d7087e027c55981231ae63faa21fc3450c9e194432386070ffa01f45138a6f0bfe049421f88290f5a2ffc826839113c240a221fc07d14de289c304860d068a1a2c346864f0ffa20947fe904d072240a447988ed11ea0b3c76a8ca51ae222643ec42f795962b6453d868b0c9e0d1c3a38feb136604a464f904d100a28dc7fe42318ffa0d9c21f82311b723dc45708b1f150e171480f8fbe84631944327864b046229fc4f98a3b15ee2ba457085c51f721f941e68c09211e26cc4d88cd1025230747eb831b1ef6035c6e18bff05fa06e485b42318c9e19443fe8231068a0bdc54b8a5317022c7c2e98dc10e8e0f3460489b3136204a44848c1d1bb60c7418d8f7b01de07ec5ff8d4911ba1e8c095825f06ed0bde1a2864f0ca2171c06b905700fa2f245138a6f165a0f3460487ad05ee3fec5ff407d8c9e194466a83cf00f908c680e8231014a028455985c51d7508c6325864f0ca2191c3fe8231144e29bc5968b91079a0ce4604908b07260e443d487ad177a371c7ce88c1034a3fa42d685c31b36168a7f4c6a112e639e472c8fe71fad08c62e287b71fd626c460e8231009a00ec01e83231485) (q (ReplayFast.packedGroup 6 0x27544ed8fa71a22242475a868b1d563dfc40483731f821a54307860b0ed6222c452877b16f61bcc0e990f8845b1ff41ca822d1056094c305805d059f2fec7554253868a10fc3fe90cb1416294c823422d868a10fc865839513ae27547d38d1112121a2c63c90291d5620241b9837103aa183c73a4113911e439c4719098804f0e540138b4d0c163aac4e48fa7158e01761a28dac804f017408988e1159629ec51b83951d5627247d3868b138632944e589991daa39e4412864f079e0f443fe8ffd112e352428c822d01a203640958375004e1dfc16782530fb242dc4348691123a10ac2b240279d56270c65287fd072a0f4406c864f1ffa3524068812b06ea0f3c44688c513923e9c34589cd1d6a272c4cc84c1004e070c2ad891c8a330e5434587fd18f20bec8148d4103aa03442604113872a0d1421f811314a6182c06b8f011d5510fe54b860b01ae171c82b41138ffa0d14865839502263aac4e489cb13863e9c4cc8ca50d1631e417d90291d5d044e3fe834521962094327860f0c161a3450588f280bb0f3428c9091146e044c4e68eb50d2a1ff44e18cc5104e0f3c1e8843f00ba23843d58c5f115923863058aca887f044c4e68eb50d2a1ff44e18cc5104e0e544e48fa70d16329421f87fd104e1a2c1e783d11cfe1eac7fe888d11ba231466a8e9f115b1f5434e443f8c2210fa34aca970c161a523a4cffd20c641bc432443f8c1e43b2089c3cf07a20e543fe8eab1efe2024307860b14162a5c529877f1fde21c43d588c5104e276c75a8113087d14661e783d1072a1ff41a290cb0a3227244e18fa7194a331463c82fb2052209c0ea80d7152e294c73f87ab20c63ff228cc7fd068a432c1e783951d562024307860b14162a5c529876f0efe3fbc44787ab11c6209c4eb89d51f4e242407fcc790e922432002c0b510020024002885a8173154c2c74005809a02d400480b9000a3ecc2ed8acf153e296c50987fd068a432c82383cd196a2c8a002c64b0ca20e543fe851911c222b419c800520b627244e18fa71cb2329417d831d06e602cc07f8d1b016d22b6848864b115923863258d57079a42443f7468f96422e3c5c582ed05d600945388a39184d1a2e015802d05fd146632883950ffa0d148658519000a27244e18fa7194a0bec63c902906e60dc406681d5025622fc4708cc510521eb43d1825e8a330d143fe90cb072a0f347c2868b1d5627244e589c31f4e26646528c9f05f631e481480cd03aa1a3c39c85188d1f192c3fe904509811a2e41287fd068a432c325864f0c8e0e54303860f0d161a3c3468d6d1f1623cc2ab8a5691e73ff47f78ff9059e1dfc4798ed50fb13e2e2ab8a9a9f0b0f343fe83452196192c32383950fce0d547668a4313f62a1c5448b210aae181c31186271d5601cc4e489cb138609e47d38999194a0bec63c8eaf819a07542604695814a028434e447f9d5639a434c40fd83a63aba05cc04d016a11fc05c89d713aa276c7d388791a22242475a8a370ffa0e54404877f1d56183c3038f7f0ab203f47c2837321e61a542bd40fd8ffa0e54404877f1d56181c3078f7f01fa355c7c540fd879e0f341e8839501fa3e2a7cec0a51f3903f62d68fe101fa27bc6164f8b8af6032c11682fa817328dc3fe8db9212202e44564e9f80ba05440a482ff121b0dd40ea825e915b355c3f740b98ffa36e4848882b104e1eac3d4890d10f21e7c1e783d10fde16b453d8ad5111a22b4385846d017124363fe88270f5620ac1e783d1072a25cc4e48f7f10121f4c0898fe118be1a7a23fc04d016a0e543fe8345219611fc4eb89d513b63e9c68889091d6a31e464f82fb20523aac7c2880903aa032c303860f07a20f3c2bd85ad1fc2439c6e9837511b6440223fc04d016a1ff46dc8e9f08fe290c8208a5688ff013405a8e9f0ffa209c3cf8db906ce1ea423f8b211652360c39c8f8a88ff1ff441387ab1cfe0d14415855906aa044c23f88b31f4e000448690459a0e2a6a820c3551a0d3a7e3fe88271b7220ac2ac85bb1d3e27ec5438a431cfe1eac4868fa708fd3a7e1aa8d451d3e408e39c8a4e9d3f0d143fe882b104e35142dd85591cfe1eac23f88b31f4e00044868dfd8e722a4a486c34518f20754814839505f60f3c1e887fd21963ff47ce8ff920c6183c811890c88ff0f3c1e887fd068a432c1ca897313923f8475588091b8e11fc307877f11ea374c6b88000816b013400480b515f22144572490595e61c5457840b5809a00244828e9f17062d7405a8dfd15b53fa62a6858e9bfb275c7d38e7914562adc539834501ae171c6ed82fd03a6076c6fe9045176d02d67f4864b17261ff405a88290f3e1ea45df8d831f2102d63258b93079a02d47358f909fd31ff46dc8827165e1e7c3d48bbf1f221c2c386848704320bb44d34e9f90a23a7c5634431886211f274fc3451fd2275c7d38ddb169a035c1a28fa7193e292c5478e790b8e0bf46fe843d03b63a7c5aa4fe99fd2403a815c2ed05d626aa80fc761203b20442fe500f8e722d2a7f4c7fd1fd220ac6c688290c8e1ea45a78b571ff717846034fe98ffa3cbc7f486470c962d3c2f085a3091a1c845ab4fe9904e1e7c3d48b570e1a1c2c10c848705da26aa482c9051fd22e827fcc3451bb640a46164fe9801229240264fab834230ba6b1c51d0a8d29264288b50920b013452489051f56) (ReplayFast.packedGroup 6 0x2d4485ec61f10322074784829f077a05840b386010d82146c2a250798c3e1afc40c881d02ce3e4614f83bc93d721544f58f910fd141863968bb6a0b710d423250258c3615ea7c8c5e91f2127ae3eb85e91ace1f5c2ef8855217a0d148128313079a38bc82d864720c241e44f589d6a17b29f44f88d33159d409636d88550c8e4184656902493d7396436d87fd0caa194c4f58a25204a0f3418e831b0076162c07c81fd03f6225c479891ca0f31b6c51287a31812409683c8b22a01f0aa4004902516ba42542f4900ea16310e42918496a15718d440e5095909e1fa2812c2a90012425442a87fd204a275c43c87e90b5a17942ef8adb17062e4c2a68e372155425684890951acd42a683788790a9a41cc48e80f10dae21a284ac8552152425485889d6a1771ce458e50b190aa342c82d88550fd639648488739066e406478e8ac8a12b1ff484a50a990aa41543c281151031428e4138e7f0f522eea84cc5e50fd9424642a908b8bd21fa2154c2a915ca0aa457c8af70012422c7e350759fba18d483a508d8cd21994833508b90a627d45408d3315d9421e3fe83cf210b1eb44144d1d8f1e3472830c0a9015a2a8430f86c0944b41545ce8a251a65415682a8785006a00dc37b434fa0c202a4056834f0d8939d6317857a85530aa473a50759fba31d41da8f0ca0c302a405686c2a0b7284454e8d33170d4166317881c9adb00fc01d859493d727ac54f49858d9e251a154cd6d05521cdc6bd86db1309415e1c990dca0ab324c1db89b6a08f0e3c20d4985930a2e7a6b6c0091ada39d2822c0d70ad141062f18ff98c3643d2603c5dd180d39d639b8b5a9adb214c154c737179100266b682a9162e2c2c56f8e7500113eae7c28ca71ba63abe307877d100d329e3088399101500260048eaf1002216c1548d6d162e2c2c56f8739194d3e2e29d85d12076277434f86111f553e161cb8e698efe2022653cca71605384e43c8e791c2641ca653c7fd1f0a20ac4eb8e590e422c3c734833706aa329c5608afd03f20c7438780f7091a2c1a653c33706aa329a7c2c7fd079a2bf41aa8e699a8a1fbc7358b05158216b4583860b1cd2209c7b8c9d713b622a673c88791d6a37ac45490729cd31f543e886991cd2201a785c28710113abe1548009162a35b44288b009ceb191c3258b071cea3a7e39c8b029ceb17842d1848d1c4f1c845874d6d855232345894d57886e13cc2324d1b8e6a2c0a646c73715bd1d0e3a3857e855300143a18afb210a0aa261bce690d390aa657d82a914a22ee2154cafb05522f2c61b887d139e32347554cd583ce1bca646cafb175e182c5c28607191a179c5384c8da1ea29c261bcafb072a30dc6468afa996b389c7554c8d98f2074c2278a7085532ebc1a3834d05511d0e0028009179a2fec3a14c3794722e12600c88511152fee4288b5e94e31ce45b94a3980ba2b72486c1d320e923ce36a886891c311c405c48ad88be22962ec85768e870014348cbcb0ab71cdc57d425383a630da05ac6250af5013631290f4804f27546888bec800b0014004804d004e2eb41ca8aef1546297c3fe80b504a62de42ad882b1a9a20a434889c3194a0dcc34ac18109811a463d18ba90f3e0e543fe88090ed61dec51a8ba48d1b060486f455b96f20e545518a1713ae27547d38d1112123aac404837306e23f0430986150ed61dec438888f174a146645f88e30de6074c17f80d10aba04ac48e8081087f070c3a14253a1c215643fe8c8c845b275468889091d5620247e083730efa053c45040b580120134002802710b62eb457783cd164a0d5405a8b79045a2b441e683d1072a2a8c50b8a5f0ffa0d1402e88f510fa35c44e78eab1012184c30a877f111621c47f788ab118a194c0d38b891cd62d9c2e58f70845b00140268009004e2eb41ca8aef16f2297c50b8aa30236017456840ff911e238c1ca80fe82370e543fe88ed10fa33144e788271d5620243d586130c2a1dfc7f740b5809a0024002802710b60f34592835515de351439c8b66804f21445a94005809a1ff405a8801072a001453f8a3b004e2ba43058eab1392270c4e68e7911663e9c6528cc51d6a046c1b98371105636346a6882903020abc3238aeb17fe3524576879f024a2ba43d48af31b0617fc3028ae709ea19142e181471fce04aa08dc7fd07a20f341e78abf01ae171c08d82fa804f001405a804d004e1ff451d89f314fe08b44158d8d1a9a20a4323865115d61eb43d485db0b4631cc44b8af3092603b446980c712ee06dc175820915c20c8c60082319a2223ea116caed13e629fc1ca89d713aa3e9c68889091d563dfc404837306e23f04303860f0ed61dbc3bd812504a2222c438888f15ea233445f88e30ec617fc3018527045a04ac00580b303be0bfa116c17301021a1412f8e6703763c2a013c005157e00140268ae5079a2b841aa80b5004e192c6838aea804f2b941e68ae106aa0e540138eab139a3ad481d8d4515cd009e1e68ae1078e20043fe83670c0e2bb401389d51a2220243bd8af105da0bac538902c804f27d44138e7f0f3e2bd417682eb04622932002c0b5009a001401387fd072a08b412986510c9e10fc3058eab138633144148a3714f613064e18ca506e20abc1b989c91f4e1a2c043888d17fe238c45f90e50aa242dc09581d521b910fe1168aca84a70e543fe882b13ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c089800711da195a003ceab0c2a1ff47c28613111e238c1ca88090ede3294662840d06e2421c003825e8caf009c75586150ffa3e14089861310e225a41ca807f0d12017417d855d0ac21a5c873868d0cae0dcc01f803b121621e42ca46978ffa06040c283731216396418e869680ff1ff4041807f010a438a013c1131ac2009a089ca291c5d009e1ca87fd0d12009c089863d9392270c7d38e59194a331463c902906e20dcc843882903aa06043d1825f11c6021c01d831d13d5009e3fe80271a9908ae07f8689045617942f4863d068a1ce4564463d872a16b444f86930296143431e88f510fa35c44e786d9007600e451b868f81ae047a31ec3cf07a20e5402e8d4118f20bec8148a3703aa034480786d91b2a0712286c6530e7235e2115c0ff0c7a08ac1a283cd0d2d08ae41283cf079a0e543fe8c3113d633bc34789c91396270c7d38ed5194a33146a08c7905f640a40ea80d10a1a3f74115450d879e0f443fe850d0e911a3e1e68cef13d630c432383950ffa3aac40486d90c0e1dbc329868f1e5e2d645a889e10bf91a3e42a86bf035621545f68c9d1642240c6a9463d926203fc1e6839514a21a3c31e89c91f4e0bec065902517db2d443a28b228c7b0f343478cef13d630c41e78647072a1ff43448eab10123e14303876b0efa1dbc4508147100a05640aa814f11da23d46528d7106ea18f43298ffd11ba097c0e1891b0b0a162c08e8697958e2154868468f969a1d1458f463d879a0f1c1b3863d1cce31cc345c0bf01cd18f65a78b8716420d5434741138ffa2fb207fc3950ffa03fc2d685e50bbe17a444f863d1056275c4ea8fa710f23444484868b1d5620247c2837106e61df43b7814f10e222fc089834515963f64566463d872a227c31e8345146e27bc5658acd1ec22b2231ec3cd072a227c34486930c7a27244e18fa7198a345c02e8a370d2e2b3268bcb4d163e231e42a8cac913f028453d8a971a2e2a4a31ec63d02951a4e01580290d26327c87e89ee8c7b3aac1ca87fd10123e1444f877d07a221c431e88c5007600e451b8a57034e41cc09088b712bd052e39c8b6081ff0e543fe80ff1056275c4ea8fa71a2224243458eab10123e141b883730efa1dec3b7814f1ac221c44478dd3029622fc471833913d6406c819825f2086020448e812b001a1c8446350339f4e07540e182ff0aba247280dc14f1ac235ae34488a09ac31f5c547414b9f4e044e1ca8c7903aa053c345811281ff24c41e783cd07a20e543fe89eb19de03fc4e489c31f4e32946628c7905f640a44138e7f03aa1eac5ff88dd04be0dd40a5906299df2a3c3a28a8681ff1ff41ca88090ede1df47558f85079a30c44f583cf113e3fbc3d5882713ae27547d3890901fd30c64fd8a298e8a280a4f5ca4b0e8a290a31ec3951d561ff44048f850ede227c3be83cf201e046c3d580ff0c7a209a44fc7fd100a23b466287d1104d1d1642a8c9c89830a5c16d41b7855200244f58737036e30c43a2425784ae270c2608cee84af15341ca87fd1d5620247c286150c261dec3b78871111630b445f8bff210e275c4ea8879123a24241b8837304ae04ac05b800d0b2a11d444f47458e6e35845598a6f144e1d144e1840d14511d1639b87451ac30e546b089c91f4e40cc8654d6187a216b45598a6f144e0e543fe86891d5620247c2877d14521b6430a865310e22e4446285dd034e2dbc56c8d1781ae01746b58d16945340cc5c041b79ac206dc39b8ab314de289c1ca8b9f145227244e18fa7081a0bec5c080cb204928a639b8745956629bc51383950ffa1a245f6840d11da4322346c3950ffa438c873904f210d10361ca87fd194a33141b990871a9a1a320dbc73718621cdc1ca87fd203623b443e8ca5139e3aac4048f850efa1dbc5cf8607079a2cb41e78ab314de28a451386470ffa103430a900f1ba6194c46d8b911aa6168c2fe85ff020a10e4092804306ea06dc12f440d881a1d124f5c2a9001227ac85e4fd9816e41ca7b0c54d0d2e275c4ea88791a22163c23986d88d2f046c2a683cd0ffa209c73f87a90f561a5c36c80d113923f647b049eb8e6e27ac819839521972e04864c05d15b140ce2f19032a17b0aa40048d6121793f763be8fdca17b27ac80dc39505f6032c39b8ad901ae2e048128b9e8db31ff47558f85201d1a5e7fe83950ffa1a5c17f81d503b6403c75589c91cf224742b5842b0db1403e30a86131fdd3f763b780fe93eb243c4e749eb872a1ff4476887d194a33144e7882b104e39fc75588091f0a1cdc3cf87ab17861dac3be8a2714de2acc7f7814f2035245639b8ab285531ff40048367055227ac57c8a8113ea213c48a8647201e16b42f285df0bd22afc5748aeb15ce035c2a68aed0c3e42f46998fdd15e22bd422386c90ad241e666f893ea01f191c4278367201e41e4576500f909e27d454087fd20ea327457a8ae10f460f3441489d71cb2403c18e90bf86762afa807c84f193a2b8432380ed20d61694575491595ca213c4fa8a8120ea2bd473f89d710f224542d685e50bbe2afc5748aeb0a9a38dc8814915909e27d4540907515ea39fc4eb8e59193a2b841e6891515d61fb419b831d01da354c5764915909e327457089f5150241d457a8e7f13ae396480789150639403e4278c9d20d62b824f5c2a90012403c4f58b5d0c8e0d9c42790950bd2) (ReplayFast.packedGroup 6 0x3ec2c94d63983a0c7a6b0c04f023d34ee23a8f109a6b1fe47d54bd1923626c2518c7fd07a23dda206c349081928862d98dea89cf13942738dbe82af056c0ab8dea943b1eac327882694330dfc138407f8ca601fa508c68d0b292836330883c9413214c40e4031872a1ae200bc53b0d41005610883e10669004e00b8015002600c44d18729210128161e98f7b10512806136876293fb35341b746e19a221b8440345638ac60bf2370ccd1128e1b842b249f98c8a17f24f1c19b032a0e32365c5df062f215418b40378d961b3443140338496093c15c82dc8063395c50e8033006e00c400b80150026278c2f084b90fde12344bd8017002a004c4fc871b12ed27e61af8a048067395c50e8013002a005c01989ab10aa348c396897693db24fc4a08f1086f315342da80d71c6238da019c0330026005400b89f9134e1fac4288a04813715346db8ea11cbd00d66bf8e5c806728440098015002e27e44d3803500d200ca035c4b91ac612f2019ca19141a153419b80330c0e005c00a801312fa395c50e806b013625fc1798cd706ae076c4bb409b86b62812035c017002a004c17182e912fe3c344fe40698c4a2572033c3270e1d00ce00b80150026191c3258a3112ba210c60d883d06f20b2401983ef070e280404d40339836210c41e82c913da01a4033806b00660fcc04d8bd11403149c3024033908620f40198c1b05920fd471780970326206c3e5875b0c0900ce1ef83e51a7638bc01949f9806a019c03588010c8a3b342f389e39412395c3958a1c929b0f7c425883c86f3005c03586470c9628c441c883d0f721f0c3e28378886739744b9897110f234442c787dd100d0de626c809b0326181201ac037002e0054009803506f226ac69a835505d2280400a8013002e0b844bf8031006a1fac4258a31004e1c5432b8a2086f328144fe894d141a004c00a80171ac2269c50c860b1422278c01b803506f2212c51887f50866201c3b5877b211110ce32587f50c1616bc2a689c91386273473c8879198a3ad46f58e371e2a32543d6843286f30de468189f893e3246c4e14379943225345068013002a005c6b089a71ec227f43058a1105ea0bcc1bc89f11fb228c27eecf0d12f927c6305864b13e13f664fe894d141a28647ec8a109ec327f43058a11002e0054009803312fe0bcc7b08a3107be3f6641e864713e100ce1ad80329ec3284432589fd0c1627c64f88f0d8b5e153471b8c491b8535867868a0510a2358440e4f0d995e281277dc7bb1eb53b2629286029c5f34ec1818e0c9ae7064c1fa4d61802a004c1d983a705e5345e1a587e499df175c2bd4929925211f264ec7890f0e01ca3cdc06f00da1e6a62ec3b9077601ca4c4c81b10321bcc0b7898898830eac1d68f0f00e6140440c4c318a9a16d48224c238272180a5f6c54d0b6a035c6698568893b10d424e4aa18b7619247cb4a3581ee2b72514c5b51b89285662088fa93e71c545e049eb81ee3bea4f0c0c305de011a4e9d0250c361d1c2ff89d30c0525a626f844a913f1fe45fc8b3c91372a9400d801913491d260eb8c228db30e6c3c188088d1b00fc616868c8d2f19e43e188408d2b0644084468d8a26061c5ff42b1863a0ac418f44718aa611c42ca4657842a0d5c125463d819a0bea28cc45b1149143600d801d008512962d38529125d113e2ea85bf172110ae2f28c9c88131b1420487ec85531184378411b8c3e2a8450a8f0c804f00241548007004e28ec53f83950ffa046c227882b210e20a46a6879f0f462bd425289c913863e9c652837106e6060421544a5872a1ff4404876b0ef628d4578444f93e629fc1ca89d713aa3e9c68889091d5620247c2837106e6184c30a876b0ef621c4447851915e110ae5ff8d4911ba08b417f905721b110362e680d71b82317417d42b38b6641ca116c1bb04f6097a08dcae913e629fc1ca87fd0d12046c41588290c8e08b44e18ca506e604946768aec850309ec0ef422d872a1ff43e8880882370e541164027947627cc53f8395079a2b8457280270e8a16b42f285df0bd22afc5748aeb15ce035c2a6811b104a194c36c89c9139639e47d38ed51b8a15a417f900f0efe0a0425287d88237153406b83cf07a20e543fe811b05fe01fc44b80870db2272473c8879215224742b4858f037a111c2158475113501fe3d584731d91009e57b802700fe41c41598ae90b5a0e543f289b302524352159c5e3056501fe838807e84af0bfc86c837480ff0e54344807f04ae27247d390d484af191c1e88a3b13e629fc3fe8eab1f0a1b6430986150ca630b457588c30b4a069c55f80ed0b9a035c6e08d73023901fe1ca8ae900fe2ba41ca87fd10121dec5788aed1ff20aca115c1bd03bd009e57b9071004d06de45081590227314c17f4027947627cc53f8395004e2ba408d90d481ff16cc2a685931c761f92013c395004e01fe4e48fa705f21ca40e9873515e2113c5734027872a1ff4404876b0ef62bc43e8882713ae3e9c62982f8800f0aa40048689036e03fc11580270b5a17942ef85e9000e27bc1a28692800f0e542d6889f0ffa001c1a28a3715962b34564850d0caa095a003c3950b5a227c3fe814b0a1a001c4e489c31f4e3294662805d06e620a451b8694800f0e5475580070c261854476805d146e2b3432a868c804f24c46b0802702260e543fe807f0c7a)) (q (ReplayFast.packedGroup 6 0x1b04323834f0b5a0aac2c9881d071e1cbc4dd8d71136604a4668854d0b5a28cc04e89e914fa03c406b8dc50ad20c0488184430892076c4328155110638ce0278122860702b40548dd90d82191c1a785ad0bbe17942f48a9514fa2074192838f1c660c0c3f54e33952a39c454c808d0116022469b8a9d0fd60cdc71986f5087a2fb2719ca99011a022c0448d3701ae2a742a681d31ca60c0471688ed1c662a228c7ccc51c4931066ec808b01120234620518d9bb220628c5c08b01120234762518990a62a428c3c0ad01521af432e8e4f15393b8e771917da2fa1af28c2cc1d1899460e8be8a9ca303068434d517f815a029c22f84b6a2fb1974762517b8e6a2ad2761c76f1d8545e63f3824c9be337c455c5177871e0c028bac60b1d6545ce38a8aaca2e317f4762516f8282180a6e5c0ab0152372a620cc411d89447e08a911ea2db251c8b5c8fb18993aa60e7821c9c9f3aa4727516987a61eb44165165892e1c2a8b1c54d19f5458621e8ca9100d393e727916122ca21fc8b38aad015a029c25d84bd08da10d48b187e513620aac53e8f9719662a228b3c0ad0152191c32586bd154945968b08aad015a029c64b84bb097a2a64236843d22ce25044dd9164a2cf15348b08aad015a02a42c786470c962a9435e86070aca33444d991658fca458e6e48a7ca2c3160c37d80ad014e0234391915d1529457e1078248a2bb12ec24e84bca2b71e1c22b87610a5610ea8acc3b7181d455e1ab87ea90471db43a74659904619628aac16d133e454e01080e884df09bc3b351518dea0b941738735222a114c5b545158c96209c2c7851508f926a617782f11351453e1539084a29b201c405877d0732374a8a5c35d00a1452609c8170a28f014425b5145964e1c5459451438ce604f42ff51418bb615da89fc50302de01ca89ec3ab103544ee60783bb103944e6109870ca26f0fa441e5135908e44ce3e283e7107544c64258d22a25f2a2400d8019003a26a2896ceff19320664084512b8e6e2f94570512985ce0b9452082e31eb6449e21c870a9d933b242ff497d94fa006c00e801912f9449629c86092211448e0b580e6a2431c7c5814e2998960c6c18e81ff01ee2b52625cc4b171931064228e288173109405c40138026310262ec01318b94236009908c8a1b004c2864d1d8026347264ec013193931d60098c749f97004c7e54989802626224f0c01313c13c6e0098f1aa187004c8614ee180263b82690c0131a41157e009855ea0cf004c8334ee580263b926c5c0131b15024600980909b53004c6d449e580262792047c013011d010e0098042949b004c52640938026024a022c01300893d260098f48808f004c0234a4180262902787c0131e1d34ce0098d32936f004c4db4ce18026338261ac013186901ce0098072981f004c6074c3d802630f288fcec51c5302b40548e28a237039c2bf50e382de058c1c6406980260114023912112f201a4387897b2236179c871511b8026448402280470e1e25ec4bc87191301445e280846480d3004c89080692236011c02089190aee14042329123181e447c88b51238026446c03485770a024484232857b008e01040b59117903a12ec00980930a8e213c88b5121802601a488a89a30dd2260402280470e1e1c7c4bd511f853e1e5c78f845b0afe0c24073511b80d2446a88ec4f309ad28661488a18a237206440f89ab00260ecc1ff840b074e293288cc28f04e144468888851222f268c88ac013008a011c38e870f12f5444600983b30122444488a835905b60a6440d5115802644441d980911232349c40d910d0532140c16d80730f2e05b40f78310a2230ecc40e8013076644542108919222231d4047881b1a3a140c3cb829d062206c431780e8a22b0d6c1ac89a322271cdc4bb51119a4a2572887c16903613bc61ac8ef0a21b443c4d187852219443e0098919181e0eec3c6910f10864442887c0130f0a2464607910f1355444640e8c3512b9443e00983bb011e024488689a305c20d6c428881d02d2106c17183f8a21b1ca44bc5075802641d2885c1bf0411442632586988e93211440c44498892110c3a451078b2a144c2c9510581ea164c0bd811c9ba3164c6e8811ca0eb214c83a510383ae0bf2880c3e521fb0d4c19a50f981ee0472215c85508550b3e1678c7894031ef450050f38f7220ea878c191021543b6427908aa1d712642d550e98ca61ed2873c8531c3543963d78eeea1c71c5c4d150e18f3e1d8a86fc5e90fe543762f288490fd9436e3058dbea1b315342ca50d78bfa43562968760a1a71efc33a8840a1a305e40bd882aa19f0aec16e50cd8ff22022865c60712e943262a889469ba3067c6e849858fee261285ec5b51c6d42a610987109123034444850958c163aaa844c8cd03bd42064698208a0c70b241fb504f81f60c724b1c7a31ddd186643889630c3127f64fe882aa08b04242d544a38a9a16d406b8bed05f623b447a82ab1ae2128a669c0d70b6a334c6e24edf8b963b7a819c5df212937e608f8df9063d40a67808808a0370874386500f843a1c4a3d8c7b11b8d3fe61ea831d030a20aa734c39b1cd103ce1ea80f3063938ee3f28e3b0b293f66312857e9f930e7c43889109f5707e41254f778b661f927b0c613100d3b3619e834c9d43109c2624d139a26351a72bc4010d7d38c63268fc89c5f) (ReplayFast.packedGroup 6 0x10a455e887f15321cac54a8e6f153a15340aa8aa50b8e384466c49bd82aa2a9443f8a990b8e1cac54a8e1108522af44de87b913c22ad47378a9d0e1615343968a8119b338b45448ef501ee0c7c7268efc93c310a455e89bd0f7221fc3958a950db61f8c0aa80ad014e01943858d83090e17b423484bc937b21fc54c80d70e562a5471086db015a029c0328e6f153a336473d84bc90ff391c43f8ab50e562a547088429157a2a2477a8e8d137a358c4d849bd88522af477a8155137a2a92105c20b063d21fe3958a950db621fc2148abd015a029c045806300ca179c3f484bd0976210c228879d1d4a1ee43b1870d215e27842bd4ea58e562a542f380ad014e12f422886db10fe022c044808d11ee3b14640860286f710a455e876b0ef61db455c8ab10f720dea708ce111d4a2a24723ce471c413a9675281f901ee31ec54e4efd88da12342ca8a9c9deb0cfc1a18a91150244c455a4ea583f205545528ea51532171c7108df1953210a455e86db10fe018c0328e6f153a1c34387854d0f7211b455887970b2a1b244ab89470fee37c2752c429157a1b6c43f80ad014e022c044808d00ca1ca455a85e70fd212f4386883108a21ee426c91709d1b03b407b8c99153938c60aa8e8c9c170fe420b44299c4210a47084a338042039a214c42915322a446a2835f1c1510a65488155154a28cc04e8715155a3a9455c87f50ef6182c4ba89c9138627344a88e79198a3ad477a8a951cde2a7432585af1b1a32546f5869b088238c415a8e1308513bd60aa8aa50156029c2e184470aca1f7c37681d30e662a041af824e9d4b2a444288d231c153a6e74988289d13182c4ba4e7b897610d42344e778c961534305858f1eda25d2723ce2d1c152f3e2d78bce9c2f05540044dc588721262614ce6114f917be06180e6869f192c2dd8c4d1c9a3e5a0aac1551cee17bc54c834f152a178c6e280a9015a1af4614808d01122af48c386871c2e123477e4e178bde2a641a78a950bc639ea614c0a91b8a02b42f78a99069e2a542f18c290d79373622c8cb294bb116452e48738f9e1d8a1a7c155152221548bd4303803e050a0aaca9106062ae405680a91b8a1b048c58661157a1fd42f78a99069e175c54e85e5156a191c53e85ad1c9626c4662882b078e26ec6b889b31a22178c54a8689015602744f48873083e107419b838f10121df43bf88a102b20554091811d009603dc5408353151137162f78e9b153136f64158dbb8306164a6d7ce69185d1c8e05580a70116022404687e50e461cbc39d8337155a2aa45408da7049e2a240f7833d1a6d21ce3fa80ab015226cc4d88d11198a202c6dd882a8cb31854405421f843e0cd22f7ce89157a21cc53e8dcd0b6a17bc32c8ab51b5e1f9232cce89157a21cc0458089011a447a2f7c873015a02a46de86470d8204541818ab910e63a2455e89b31a2236f432380ad01521b043038e47151237342a68cd114fa16d42b289b1055637145428e170b2a10942b380d5183a0d3c2c185590d1202744f48ab50bde127c1a186591016201c276828900be2494370844c9c8f20f41f28a909c2f03dc70b4dbd93620aac4d98cd110e637342a68a7d0b6a02b40548e37151236f436086071b8a391a6decdbd1d130c0c55c87f51b9a21cc2a68a7d0b6a02b40548e89156a392c4d989b119a2344466282ab1d4a209c2c7879f0f5211b43858aac9d4b191c360860710fe25d477185649d130c0c55c87f51b9a21cc1a7854d14fa16d405680a9022a17a43608a950c8e3b2c5568a911a0615342da80ab0152022c044808d1a6e3a2454480f71c6e0cec4af84a31df20e3c77a8c4c9d13023404580891a6e208405580a91c5a0d540138e89083d3a1671b8e1690e721cc73bcf031569392639c8a9490e729f472488729c73346454448738fc60c0c55c88730c2a181c6e6854d14fa16d42c18559015a02a43f289b1137633141558d711c722a2471b86470d7a17bc24f80f7220e0c0c55c868914660274548884d157a03d471f8897111a221446281a702421cdc0274e3f8f5a0f4c61d4e399a322a4207ac0f50caa164a68cc0ab014e1c7439b8ea490f70aac662887a8cb328cc04e865890e70c0c55c8d190fea38e232cc0f71c6e0ac46269107030e21cc32c4d199a3238e67428abc9a3338e468c8a951b9a153453e85b5015a029c7258ab5022a17a48b384bd097610f42368e3e9c93372473b4d198112022c0468ec51b9a153453e85b506062ae42ac849f0e6a3c1455a8aa9022a3bb468c8807139239e42b28dc5087a2a1471ec6f503de38f268cc0650ed61dbc55886f108c613542fe8e491a3138e66e6854d14fa16d41818ab9136633446888565100e10f43b5877b1c7145f64eb88269b9b02b4054808b0112023454e8d5b1b9a2ad42ef917c9ddb275c4ea8e791a2245842b24ee3887a32a26ecc5ff05c63bb26e6cd5b153a02b4054808b011202347714c8181923bb4620c2ef12310c0e8c48302889313542fe430386062ad42248c8114f9112605680a91bb21b040458089011a3104224918298830c0c55a8c41157a463405680a91bb21b04323834f0b5a1e145588cb7997639fa224cdd9103a112454283b3152111261818ab515520d3c65b84491532178c6e64e7184e21da265bc5ad196d11261818ab5069e16b43f28303156a153405680a91bb2))) (q (q (ReplayFast.packedGroup 6 0x2ff2030c37b15520c9454a845f087a05540308065188219126adc5831ab60c9454a837b115a2aa26b2c3cd063526f61928a95015a029c4de84b7090a37ea659c60b1e0d32c61bd8d6515512ab655a837b155235944dec37b15520c944de8a9492331c8c3b58325152a0dec55486f11232117c54c49bd88a637ea406c325152a0dec5548155154a38c455a8e43101a2a6248cc37b1552055455287230c161dac6288f06864b2a44556849f0116018c046806522f626f465884631232373c3cc87cd10a2375c24b8324923332c44de837b155245ec37981151232214440c4919815602a4045808900c601846fd8cb3039607cc48c835f05e20f0c7054cb186f62aa48bd8aad015602a40458063004610dc6588dc910a22ae4391876f15621d9c1388a1905c60e1437981f306be105a658caad086a26f4045808d1b9e32c26e4c02306f62aa48bd80630fd61bcc1ad8d2303e532c63e683258e160c924ded17b155a26f40108023086e212c74e811500c601946588dcb1b9e1e642148dc905e5372e08a8ca10ece2ae4558876f0e4532c6045806304e228646e549bda2f6212c6918a811d3a022c7548aad00ca127c231808d1bae125c4de4c4182aa2a943038d5b1bba1f9454c89b319a23c1a556d17b064a2ab454e8d5b22822a64031806506f62aa43788dcf0f321bd40e9808b011202346588d371bde38b46208df11512124c48c8e0d157a1f3438682350fde2ac43d1808b01120234032859b14fa035c19d82fd11da33146048a8d1d5a3b12706c06300c2210c898881d05e20ef26f7c37b1552394c37a4cb186f638f45544aad86f62aa471e849f0b061c7c556837b15521bd48bd8def00c601943788dcf0f32074c0458089011a34dc8168e2d151237c42368497004232c454c854d14fa035c19d8f111c2a0bf26f8c08b011a1c3c38582351c1a1f326f7c08d0046071c24b870e9bb3022c044808d0c8e37647624ded8c9639fa6e7c37b15521dac3c28dce9bbf165c6458d8c9bab007c0734dcf8e462ae26e6c0210285372642383a71b95344e3058d1312e9359639b8be5150122a64e488a913992ff60aa8d4715492a161a48a7c901b171c53e40318ff200c2391c80d156a29f43918a9902aa2a942e2860b1aca2a1417182e1151a2a243fc834317fa1f926b2c7231532055455285c50c160d2406b87e51b6626cc3ee8eda90ff1fe41ca9028901b1c8c54c8155154a182c0458089011a21fc17882e705da2a3469b8a890ff20e5440689c91f4e29f4640c0d706760bea43fc155154a1c8c54c860b19020b8c54687f9100e270c66282e1151221fc04582e5043a2a441ad87eb10962af4604879f0f521c345564c8190fe055455287231532182c1bd8aa9011602240468d371ca629f42e380d70dea10f4824887f1ca60dec5548a8114fa1c8c54c808d0116022469b86f500ba0e5454682ef05d2246410e8453086a2a544dec70f1d4521fe3918a9902aa2a94305806500c2200432280ab014e022c044808d1902373c69b891910fe2a441af824f03a6201c4e48fa714fa035c73082ff06760e546b2487f811a022c0448c811a6e0554552860b0fea1fdc3fc8abd15623b1454684d505d217f454486470ce22a747868a7c8e470dec554887f156a04546e489bd0e4615fc04580ab014e37346e782211bda09326e7c37b155202ac05381e5039e09226e4c87f156a26f464080610bdd32061bd8aa90156029c6e4487f80c232042f78723155a05541bd8aa9011a022c0448c811a6e29f443f857f08be1f8c2bd8e950be11ed632787b4990337ec1bd8aa908b226f45f2837b155211646e7857f004232026e7c37b155211644de86f514fa3b5c43fc155154a373c43f89c89b9f181c4ba8eab101e2af45488a8d071e3ac46e54c8180c2039a4f0c5f10aed1c8e39189e1152a26f439a8ab522622a42620c37b155202ac05381e522bd1c8e55e87f502aa2a944de808b011202346ef8d37188200840118723151a0bcc6b18e2d13922ad453e887f9ab243ea391c37b15522af4046808b011226f46ef8d37188211640108155154a278454a82e9151232044e487231ab221fc55a85cf1b9d320603089750c0e446a391c0210fea05545528a951392270c6ac8cc5104e1e7c548870b09262a7465885b70e462ad2620ccb319022a246ea8a8d05e231026eac7f502aa2a940458089011a358c1e689c3198a3b146c6882b1ab637526efc37b155237ec22c8be49b9307bc6ef4d63872a2022658c37b1552023408a8cb10afe116448c8cd9892e2fca658c37b15520184658857317ca039a658c061199a039a4f0c9bd06f62aa40aa8aa5011602240468e4308be45fc55a86f517ca121c53e81d303ca34dc6e4891921f626cc0948c7905e22a324deca81137a1cdc55a49bd95020dec5548e431c9121fe08a8155154a191c3258a9d1cce32c4639458d8b1a38da321c1f9040d0dee1bd8a7c88d30f7c41d437b86f645ca214c8471a4d0dee7108429157a11a41bd8e2d1dea2a221bdc429157a33643dc8ab10d920dec3958a951cde2a744de8a851c2202b405384691c5a33344f08a891bde12dc07b843d063e190c37644699c8e33643958a951cde2a740aa8aa510fe2a642e386db015a029c0458065151203dc6f88709043a12dc011846899b31cac54a89bd150a1c2c2438dfa93c3) (ReplayFast.packedGroup 6 0x1404281857e9f6b0a7c14e83109f0b01848a34f6d80c2303c3b1437d80c20eb41d5837d00e630d426786009ec7018400e90fe9e4b149c791c605190a17f4790c1631a2d3c46594871d16593c0e05f81089dfb1c3c38582c704393bd6030862d0c6201ca773c5b71b6d3b6e31186029daf2e8c763c7f517413b0e5cc8eb18e522e7a752c7670ec20b0c1384ea38e2a2cfa74ec72515c53a56030801b003200744b54e918e3a2e6a649c0611cf6324c40b8c5d09ea1d9c3b082c308513a361608270992739ec7418c9317321ca45cf87eb06ba3a163968aec9d070184314862b18ba31d273dc06122762062737c06110a23b82731c06108be43d437886f514da140c14e80729ca7148c21c84d69c9f018426780730c4204cc2ff4e4d812a026424b8e4b8042042a724c7c51081345e0c88d169c8f066c0c985fe9c8712242d14e3d86862bf271cc3e907ce34da718c103011d090e030824300a138b64ea8c089c430f347634e17879a0c8a70ac54d0b623c12709c72d15bd38463fa8e909c1b2a6434d4e0b8e562c0a6fdc5e10d2937c6107824a9bdf177c2d14ddd8fee3a3c7044dd98b5e39da141c2830fb1374627a84d89b9f15346e5c9f1100d372659f87151681371659f81db15c529e653c8ae09b7318142fe81630285358e03686449ab71dec59f4d1981ae21fa68bc0c502852ac6030883d156220e2674d121161d143603080190a1914de29b8b9689f7335c30285fd02c613ec3224cd78a3613c42a34cb1878218142fe8ca782c613fc3224c9787e230a262fc67918831efc41c4c298f8220ea5fec2c90f9524062a680f701ae16d419d8c4d11f624046688d711282159c3038dd0942b28546264abd80c2006c00e8019134d2ae63958b6a956b0aec1264ab1832e23f2556c2c7011301840444aa98a6e201a552c72d15e512863ef84a08f9315347e640078446001a013c821004d001617a80048f8f01840af80728c7f1f1c04c87c88c7718ec037863e800f20840034a9d8fee3b0a54cc5b51c25009e17a8026952b1fe47e0400590420012548c7fb20112a363fe8f24898f131c8ad437986760de2544c0a118bd2a166c190b49503287c8134a7d86ce3ed250cc7fd1e41208e364882293d31fe465349e78ff23e12287c5c11a2d10b6216850e937b14b47b149b58ff2358a4b4c7fd1b7124663fe8f2292271ee4389401586a60052406c5d71ce9109e2138968887f09fc21f4723857e42ba34ac5231b8910a60e88a1886f7072488c4325818a1a52162c0610036006400e897a82ab018400d8019003a26aa08acce9013902ae06290f0813b018400c801d00362902046caf7042a2ef2045c0610589022600d906680cb2e0c5e68bcf1725018e45b895280c30234045808900c234dc5488063156a019453e833b151232b404e8851157102760318ab5011a022c04480611a6e019453e833b15120dec5548325152a0cdc7358a9d1c862a640aa8aa50c16246473c89c91d050196046808b0112018469b837b15520c9454a8063156a390c54c8155154a29f42e380d700ca2ae4391860b0ed61bcc37881d3087a41247304065811a022c04480611a6e018c55a8a91013a0d545448a7d00ca0dec5548325152a390c54c811510a2029c54680ab071e0fec214883d0fd2191c2f08379153910a60308e168157018c55a8a9110a2045440e40a7874e207204ec063156a2a4404e8c8f15710276046808b0112018469b837b15520c9454a8e6b153a390c54c872312321dac4a986f310fa398a032c37b15520c9454a8063156a390c54c8a9106be39ac54e854d0156029c12781d3011a022c04480611a6e05545528d2310a22ae453e860b19ad018e548808d011602240308d37064a2a541bd8aa902aa2a940318065013a2a6422f8c971ab610a437a85ad153a29f46e781d306922ac43cc8e4b1bba26cc4d88129198a37b455e857f108e032c8bb881c813b2a44046808b0112018469b809d067a38e2054c7db104d02760aa8aa515220dec5548737150226d455c85c5011a022c04480611a6e02ac05480a7013a27a440686070c1218347628d1915121f944d989b119a204a46628c1d137a074c12486f30dea07e46e7843d11ee29f418d840d01ae0f1c1c782850ad2107444787dd108e244c2fe8abd073e191c79249bd811a022c0448061185234da406c155154a0dec55485c5011a022c04480611a6e1f944d98cd1101a074c37a843d1dce29f2406c80d14f926d60aa8aa50b8a1c8c305876b136a26cc6688129137a29f4046808b0112018469b837b1552035c730890d921a15b24dec08d011602240308a851a6d26d60aa8aa50b8a0234045808900c234dc54287e4901b04a4046808b011201847308d3688530c9454a837b1b2e2aa2056c45f0afd01865568061066e0c9454a81151cd62a7454889b5157224644a482ab1bb20dec5548325152a390c54c8061066e39ac54e854d101a10a2030c37b15520c9454a806115220d6c7358a9d136a2ae448c89490556390c54c880d015a1534214ce8514f902b603081151bb1018655a8325152a0dec5548155137a2a740308abd1c9e32c422f85ec80c32ad44de8a9106f62aa41928a9502aa02b4053806300ca018425e86f11b9e1e642148ddd0bd901864de8a9d152220341bd8aa9064a2a5422f8a9900c210a455c891913ce)) (q (ReplayFast.packedGroup 6 0x389c56f5295864a16aa949cb49179a2c5c93c89b4a5231f3404e5281a5022e12862d0c5162d395e2018e56a51f13cc21b8462a51b2efc945c71d17914a265a28bc316261dbc8e65287968a2f2c0138b1298972c846258aeaa50b2d1c5e6802716294a0e59c8027160d4a065b985b1172949fe3b78b8ea4fb2dbc38f8bbc93df00044f7527b8ede2d0a93cc76f178d49de5b0871f16f949d65a5871f16ad49ce9378ce9004e49c659a871f168149be0048b48a4db2d648728b56a4d702641fa526991ee10dc0494dc59b8a2bfa933cb31067a2c5a932c66f003a00647a45263886a125a930cb3f0e522d1292fc1f505413b9e66282ab10561f745fc87fb16da2eec7738b8ea4bb170c5c4525b97b62d6a92ccbb924af1cac5b95255a4aa1ff43fd8b42a4ab2d243ff8bc6a4a71ca45e55251a4862f2a91bc0c1246d493e7a68b470ffe2f128ffcbd317022f245c8854d23fd49366b48808948b1c645e0446788ce11ac0108a44a497166c24b52498ede26d2922cd69248a2eda923c3ed07de006a922c76d1789490e3948bb8a4832dec5be871b15d148a690a9228a47f36443fe8b46a47b20ac41487a9243d48ee16482c10ec548a69148bcca3d347a45c252398012372291bc15f02852f765ee8b6f172216dc5d55235839e1c4a919cb211d9a2c1a918cb7f0d9e2df2917c3e5232d486e90d8b94a45b338440f522b9672153459b5205a40a2dea914c7f50ff62f1237ec6fd1785487690e8b70a44f2ec4912c71f16d1488e5db8bbf0e362be2910cbcd1726192c5d65207a40e2e2a90fcba70c962e324f9c9f31771487638f8bbea4372ebc5b98b851782182c04d521996e61c7c5e04e359c6a2ecc3678bb0a42f2ebc5c285af1729484e9098b94a42b1fd43fb8bc6a4272ebc6598b84a3ff2f0c5c091ff175548465c8864b1755483e16c82a0a41b2f545da520b903e20641d3885ca41347dc5e452078c962e92902c60b1749480e3948b8aa40348049018acb0b762de2901c5af0b6a2b42900cb8916ea171c56651ff8c162a728fecb1d0e3e2ca28fdcd1b162547e63058b52a3ef1ca45db51f58e522c328f9c2e30e8d47c60ff8de2a3df1c544bc51ed8c4e399a8f5c06f00e20f0a8f4c5c50b662ebc32e8b94a3cf0f241e58bfea15707bc1ac8310936f214c85589b6a36b006c8da51e585ae0f8420f458d92ae23ec2c651e39d9223dc30151e18afe15dc06585ad19ca0bea8efc62520ce20643c28d1d02c205ac764860311ee15fa6f8c1e31be147762f18e62a3b71ee442051d985ca0b9c02351d781ae2bf28eac1030b55474e0f28c6ca3a310f45f2496d83d60c4232dc86d12da196a8e7c48d0e21469e1e084b6a32b19ec33c8088a2270bb4175806892bb444c33d867912ba20c404e8faf85da086c17591c10e25257617691130cf219ec4ae883b07e202724aed1130ce219ec3e28faf234e2572889c2ed22264654420919905d647042d5519587e20fcc41991a723520274049919506670ccc38951139b1220f48e483f107e6469c00c9112a39b0e544da89f506e5472e175808e9943328440e83b71a39390e2ec8e42a3930fc41f9801ca38f15f453680e6a3871aa48e151c5890e2fba8e1c6a50aed46fe8d9867b237d465600e848f232941263e19048a383124c0235199820e46628dfd1b30cf200628dec5cd0b922b228ddcaad0e1d46e63bd8806a36f124c38951b5803200744d051b3820a16aa8d8c7bd0f7614328d7c8cd111546b633d81070e1216aa8d5c4d51d4946a624984950032011a8d3c21900361f0c38051a5803a006400d80249bff181c6ff51a38e6e2bca8d0c16d01d1467e126824b052a0b728cec07308c215da8cdc06f02ca151435e51998f861f14286519790be20e28cacfaf0b55464e57d8b1717ca2ee2727c6631c9d36066c0869ca323073c0e58248a31b0b9c17289a0a3173c3473083790c16183430481dd1f910a4e2818851231610740b4807305260e3447c818905e2187c0a2518b8a060a6403990e3056e0b6a8c4c35f0832106c16c816900e51ec63d987b0a30f17346e0518387620ebc039517f9cce45040b5850100e545ee2ff85fd0272133c039517786ae01428b9c5db0b4545c62f38866a2cf2b1c1a18b1aa2bf1ffc59d515b9036206431b8c5ca2b30fc4724514b83ca1bd28a3c8511f95400e38690030e1d1fc62f287f084d709ac00d513f8f8a20ea89dcd1d103d447e1d283a300e5446640f90ff875a0eac03950f7903a20641d68d1ca1e30e2474650c3976e1cc457c406180c2456285ac061227d42be030914aa0eb018483a401380c2004a62ec06118b94236030908c9a3b018468e4a2580c2289264ec061193931d60308c749f9701847e5505580c241524c4c06113113c6e0308f1aa0cf0184861503f80c240fa770c0611dc134860308d208abf01842af4ee580c23b926c5c0611b15006e030801a8033018400c401d80c200727d7c0611f5d3c3e0308f0e9a9f01846a74d3380c234ca4dbc061136d31c60308c7099c301846704c3580c230d2622c06118890146030805080a7018402948fd80c223f2039c06100e5303e0308c0e987b018461e4bd18a9a2f447bb4c578a9e154462b504989161c42813c0610c4e188c03941279116049c44b500980c2007487b4e6580c219d433b8e649f9b018478787989f83) (q (ReplayFast.packedGroup 6 0x509630a86131ba5508e26a940708925086302816319393a7674e8b40a83f50348138742a83b2c0c19e8b1ca8372c1419e8b1ea8330b9c4bd540181ca5002870c90b13ae0dc4414825121c1505e1ca837092c30d1c4b05415872a36aa9c0d38128271fd45ae5411a5fe20a2a07c9d5097e3e3c3a7540da04e17faa05cb610c162d9a9f7d3ef18154bce1c384d10c090dfe14d92e506fe1b72872c3ab18693b9e6628ee7243e439497954099a7e07c461a540789aa10ec3b0852b2749501616387cea80723644145401a04e15fa9ffc48508754fee9fd874ea7fb17fc2fe8139099601ca106c20d01114fee30384bf0bf94fe6813911a8907120c0495009803240229fbd0e30c8926a617489a8a5b3187496c53f58d2a16aa9f9c01d0a1a43aa9f8c61b0aed4fbe2688092a787134400e4d6380e2358a2e4d3c30b8a17229f6d20717714fae0f5918305414fa600e813f0c094f9e7978b5ea7cb2de429d8b60a7c71c8457753e195d207fc58f437fa5f2099c2fc84d305de0dfc1c645a9808e010c2d453df95e21ce45b453dda23e0e32690c8511a414f6e16182bf0e254f6633a8677227e0072630c3ab18c14f5e3968af8a7ab493c9508ba9249e3dca9e9c66f0ce600729e8c52d0f994f3e32f866300394f36592860b163d4f2e5b893c98e562eda9d5d3ab17514f1e9e28b630b962b329e2c5b10b6a2b229e1cb610b9e2de29e0cb1f1bc62b2a9bed37d104d076e58281db15d14da61d1826126d117262e48b66a77f15346db53bd8c1638429ddc34115c94ee60ba90d7267600729dbc2d7276d21ce1c5876686ff0bc41bf809110e50e0e30183830ecd4ede10682caa76b17f42ff84f3027201ca9d9c2ef275d4ec65e08afb0e4e2dca74cc7f70ede3a647b953af8122024c0479290a75b23cc44b53ab8c162dfa9d4c13f0cc618029d3cb7d17764cf454e426f84de024c9d2c76126761f3a9d1c00927432cfc3968ae28d030264340539f8122024c04791eea73b009c586539b9b92357e0138b0f15be2b0457e81ff0f520cfc1e68d5f18114e6698991e311ee4e5e04b92369ce74cec86b8e72a4bb1c7c5b3500da01a2d8c92e8b74a72b4cf45be5345a68a2e4a99ed33d177d4e4e30181751dd528364248a0ca7230b9c17289a2a71f3644405538d9b224e2e4059389a57a2cca9c3c2e713454e1632e85fca7071ff49c0d09b104d16f62de844f0b822d8a86dcbc5171e2ea486d8b7ea6fb4df45ac537f8112143419a537d8f5e2d5a9bdca8d1cfe2d0a9bccb43004e2c429bbc0c500854dd60048b3ca6e7487c9995371968e2cf43058b36a6df48445e5536d832216aa853d0a717094dae99a8826a1af134c86b536985aa0a829b3c043008a43f286ac4d321a94d9659e864b16710a5e14b83c2a6c70584775536189a6197c2fe534b8fba4d2c2a98b4ea6bf0dc40bf812aa6bb2e3471b8ad4a6b72e3c71b8ad6a6b31c8455f535796f22e245858cff15a14b0e4aa8b91170216d456c4955a58625529aac37506e60ab412f5353826601ca98cc7f926314d4659c93451d554d3e00c813704c601ca7d0c1611f414d363b78030a6970dcc1ba83c90796096c5018a4b18054d2658e8db716514d0e9a18b36a68f3f8455153459712182c5ba5343872a2c129a0c09d1f0e290299fc0bf00854cf63058ba6a63b4c745bd533b8ec20b0c3b35339867a0d245615337967e302459353358f524cce5a08969165147be00c82c5003647ba998d31501214cbe5c98b83162a33fc56d532d812a1f3a131c7c104c61d8a995c13d011d074616c81d103c2073c150840b0489472e17691caa6531dec4da532790824c6c2fe53258cba168a991c715164d4c8616b8418a63f26d4585531d8e2a2df298dc52711ed4c661ca8374a62f169c05f8f48a62b09ac3b1506d826604f483680729c1f2d7c5a78b53247e383a989c5fd261a180a836d06d011d4c461e68b1ea61f478c05a930d832a48da2decacd0b7a2b22985cbab15b2171c5c05309968e0f3459753078bae354a982cd5708ca13fc2fe53038032050a980c61b132938265aa8e0916b14bfe3d487a317754bf6323860485770b0415d82a0a5f72c9c19e8b0ca5f3099c3b352f796e64bd639a8bcaa5e72e3c3258ba8a5e33bfc64c866f0a194ace0cd92b2a5df0bc41778f48a5db0c942d452eb97262c5459792e984722b6a973c6710b454b9691d82670ec61d9c26987cea5c71dbc5955283a5062e52970c5f50ec214b43e752df968a3aac58952dd85ca0b9c04752db8042135495a4d3390a234ca51ccafb14722c5a6bfcd7f1cbd4b663108072a4f74b4493d8806a5af19bc00d52d5970615345c952d385ca0b9c7a452d19d564b3e7598b10a573025c95c52cd85ca2902965ceb316854b2659c80f715894b1e8c190aa8d870b2441c44018802100c36152c5966e2e140138b04a58717342d98acca583211c69952bf8c96384295ec39516014abe27f846b1aae1194313860500424aba95dc1eb23060c4295cc09907f14ade17582ed01254ad69588604a567025c0c988f70c094ac60b192af8326050a956cb2725570d0c56952a9989e49a42fe52a7803214948b75249968a2f0c5e4924916254a961ff82a0a5474a6c94f527f8a9a49fa950c80b0c163dcc5bf529f95f64a763908bc0a537389c013929996824a5e3908ae29c4f) (ReplayFast.packedGroup 6 0x2c145288ae8ab0742e446b93f4ab032edc38a8bbeaaff0b84594557d8e562b229facb550e2a2d5a91cc5e127e6064c0cb93f50c0937ce5998b5516b24af46f950b9a17248e45ab92392af71c545aa50b9a1724dcaabbc85b0fd54dce5d28715174d48e61ad835f247142e6abb8bbf16fa2ec49ca8d912966272473c89c3198a273475a9373161e2d041ca8fa717822aac5338a1f1462421c56a85c701ae110417f8bff03ba075c85c47c99782287c5c6921f0b5e15346e7858f08821f229b9d3730fde178455c537397820b849b95579979a2e4c9109482aaef55e4abb8715176d55e63f785e12a7155dea8b841124021c54abac60b2a6a2e2c56992071ee33dc464a55738bc20c942d25571a8e62752ab7c0c102be03a2ab6cb5f247e55ac5ae4edf96962b1c06b8edeaad74e2c4e4891d2ad315345a7556797062cdc5c28dab163d55964218f1aaac7210c60d88190eb61802ab0c0c92ab9557e41e83f305921efc0aa4995a9c22652aaec02129e21812aadc1610bfd5566833947118b9555e70d861f19c231942fe52b988424ae40c6808aaaab00245a055538e5a2beaaa8d0790ac9553e427861f1c36206462e84f7295d50f6a1e9444aa9b3484428835b1a4a349c61a9545aa8a3ed2aa5cba52a931c6c577554797622c3c5798b5714a2545419c8b28aa8b030c074554386720d14561554195fe357c58b553f9e420cd2a9ec5ff0bfa1a5494a553b8e2a4e72a9cc715244954de3d48bccaa6b1ea45dc55338c0a27040648143265b025c99654ada95a2b6aa98c5030f3954be047809301223862a96c83d107249ac5fe552b86b63bda25ac047012612d2a94d3371771549e97f87a1178d549630d85e50aed548e0b18eeaaa4313c42a2551f91a23a22a11d42325ba476448185aaaa3b111c5b9551b8e3e2dcaa8cc4cf0c3a17f2a4bc019292d545e38a8bb8aa2b212c6754f6997662e949028b8b1ed237b2a89c941127d54460e38044aa1f1c9c5775509aa121692a86c02102114c469888b36aa17177c6a995098b461a54790550796c21c9c57455058f7e53daa81c6251e3553fe41c94ff107951c63c79470aa030ce458954ff9e4a2ff2790c5fd1e421812a7ec33f063d53ee0f682a0a9f34cac2ff54f787ce0fa48044dcf8c16373a834d069172153d60f386f6a9e730d440881f10ded420e5a69083160153c629384d89a6315fca008d1d1a62207aa77cd1d103e1bdc14d83bca9db2e3c6268ad6a9d71894a4854e98c3e211478d54e78e522d52a72c729167d49ae04b926aa9c71ffc41154e1812e008426881430c09537e36e85ff053653760b08072a9b72c9458f8afd1b862b0a770c8471dc1536658686c7161d535e29585270876024aa6acb4116861dbc78c54d3812e02543e554d1909a33aaa67c84d226d533664e875b0c4253323cac7bf0f29533609986009e4b14ac79254cb8da211329a7c607272a52542fe876f269d3b660628ed90c0a13d42ff54c99ac617faa63c4491ac65082a62c28f184d530e9a88b06a84313542249421235553060f6905ea69f12fc78c5315a62a4d3c0484f198d9e3c62a5fc627204e327482f828f0ec54b2e96892caa97b134c4e054bba45e21029fdd3fb100d52e62698a3ca96f46e45aa54b5864a17fa0f1c35903c60c42a59cbb116824e543bd87f9100d311e2678c46a9630f9c1f48abca39b1fe48e654af8a0617f2a56cb83172628a458a41c584b60712a55c2f1011d52a60c4815d2605529e0f8902713c1529627a8604a7c34f8418d8b1ea9472df49f093c0a94334dc1ca8e94a82f1fe4a0b52378bfe15fc0c99236a93f48ec3b1837b0ded519e2699466a93b080c431549b8ffe246aa4ccb830b662e4aa4bc01b003a25e2a4ad3ab17893866981801d1c31524e1778090a19b4af486654918bfe48dc2bf53b989aa4ee2a47cc79160150060369400a91b19c441c50f1906a43c4302548b84ce0bc461389a09dcb029c7725489a62615faa43cc0f0c56521661e881ca907153480254818e8e478aa3fc5d30b9a2de2a3ec85d103151ee58585d3158151e657f8349158951de61a881105b210620e6c2bf039a0882802c7fd28e64012a3ac141012551ce3fe8946a8e318a440c546f89aa0242a36cc0f103d51ae3c6889d05a63db43b385270f9d51a61d9831105ca0ecc40f8c0f05c6037c98984d5222112d62a384b49d073a0c73d54679382511a7f6cfed175951968c18416a8c717345695461867a0c72969c77d0c1e25d279acf3525a5517e2a68b1e9137007444d4f438ff63d0aa2ecc350bea4be29b3c2eb05da4d9aa2dcb630c962d9aa2cc0a501421a823c0c60f0f0225d2a2bcb11072a2d0a3c1c783072e3d9aa2ac09309b1514e40389b526e146ae01191aaa8a30cf4585426583c20994150544f89aa2702a26c9ad0c162692a25c1eb054151261338c34a88f409c8bd53ff89aa4ffa7b1c0191ec5511662e881e8e071c0c2c75443a68e2a5c2e28aa2a8831874282543f986a45eaa1ec4cf0a0919661ce8658a7e3178c9f8543b8c2a055c40545898a223a8223dc5130b1210bc23d543982ba06ba8ded1bd159617545b05437899e48b2a1ac53b16e550ce071857ea86350c40f88c350db950c614d878503d231742678ea4a85f30d440f542d86862b02a15c6630bfd50a64cc89d8a84f4df45a9864b169d))))) (q (q (q (ReplayFast.packedGroup 6 0x28c4413908708823ff444b892b1712295c5078b750bd62b3424f80d71b860bfc3ef847b216e06e4383432d8a9a3aac77689c9247a32548748e79123a285c52f8aa31ffa3f9c36886d310c9016e55884a3195a212c1aa87ef0b5a215402d8b0516162c5c56090c70c16192c7b8405b9562128c656884b1b2221541968b41166e2cf49b8922b16922b143258dc30f52016a196cab10802128c656884b1b2221541aa80090d7e56a445894c705da0bac526832d00823656202824c916322c469dd3951913312c56a48b18a9a0e544588c4b27561b3c4f88f7298973aac6ca8a2891632b44acd8ad68d7f0e546c88b7d16f22e1432587a9104e275468892a11d56531c17682eb2899128e558840125321a242518b47177e28ac55b8b8317262c545978adb0b6a0cec07b9567179a4c248058a1511f60e441c98cd114524cbc27586188947128c5c68b7516722c845838acd072a035c19d82fb11da331460e959710aa283469183c71895128e42a8d4f1162128c5a0871f166a17a43f9835f252d128e4f6854d09462c3c58b8afd158255048638d6f181217a44eb8b0310f234ea251c9ed10aa4a7c1ca88551662567456e843d0b6a035c19d80f70de242942518c9d0c0e2dcc0d685e90d7d27b66c88b7d170a2c1458f931115961ea464482389163353c6c888550db627b45a08b3724562d2457f8b1916862b144c285b501ae0cec07b94d525364ba4458811d071e0d7c1e3819f083527b66a78d9113da215494fcd231abd27b642a929f13da56ae1af90de9a9f215450694cf10721fa469183e70bd2353a50ac0d706762852974c7af130a2754777529995624a645a38bbf175a2e4c58a8b2f2ace2f3461f930913ae3964974556790965056691872115f14a6620092991b22505459b8b3d16724cd45a45415a532559c5c6934516422c1c5ca87a92829559e20092991b22559c5be8ba7266a2f02ab3c40125323644ad495670a9a4cd450b8aa3164a2c2caa3c7a9079a20a44ea89091a22275c1ca8dab0c2a184caa353358b5e1534305864b1dda4cd464a556796f22c1458f8395187e1ea4ab389d50c0e242484e8918ab532ebc5c28b170c163aacad3c9c91cf256965148adcab473254a66cc0916494a66558884b107a20e43f487eb1a4631c41f383e9066e17ac94c87bf29994a66028924f0f96389c29084b7087a56841188395253156865c68bed8e422baa118c33704622fb4a51cabf0e422b52118cb79294608c4950559d970a2c5c598930115b9566e3258a90a99b528400e8e39234a006c00c897d289a334c4d64ab196ba566c1708b3308022ac4acd94cd16ae2d345a78b1b16be426c2a68c0913aa26145ac959d2b3f1c84572559dab0617a466649ed97822f1c36789eca99b212469694ccab37566c599430181ae16d473c8fa719fe405418054d58b6a2d045a18f731392272c4e18e79133221ec67f871f18865352acdd59b156256745ab8b0116be009c1ab87ef0bd2563aaced59b1666364495e8b57169a280c5478b4f16362c045af909b0a9a3cbc50c8dab13ae275430a86131a222424aa3ce69136a374c45c88db2a8d566e5588401141a212441c87eb0fd20b242f494cd07e60d5c6a754cd90921fa42f48a0d10720b24a9683f5299a1bc4379928f269d2ac65588b5cab331c7c5b84ab195622d5aacbd0531729565694786f09fc717ac3f7418588ea15347d38879123a0bfc9df85950da21b4c06881851fc5564e38f8b6cab231c7c59a558f8e3e2d2aac6c91d2b171b3c5ac558983d231b2ac1c1ef1a2a31b43c49420aadb4a3c9ead33b269f0dec3b34ab188022ac46c8934f169a4f5459e937116920b8459c864b0b5e48ac7768f2aa7ab4d3c170920108022ac45a68d9116be47e47978b4f247a1534776534f95622d345638b530c164e34ab689c90fbe39e46e18b0095632ccc2008ab105c22d349a794c720554d3e95e87f927aa27244e58e7913324d3c58087f92b062b5c367956aab0f557c41c4ea79d4e4e2aac2d26b10812ac62008b4d15620b94aa494c705ce26aaaa4c2e51cae56141738eeb00de01b40b187992a9217f2ac2c5ff0c0a358c27a879905ce552693486f09caf534c4208193256617fc3028d6309ea1e643784ab1a57a1fe472b83c710822ac4aa48ac72b0a434c3e08154ab0b4f544e489cb1cf22664580934f2b0728a45a75549a9a604cc09e94c7193a023ca9dc1cb0de52ac61e388410bfe181427a86450a4e05a455887c102aa06749cdc0c70219395e9cd92bd0ff20dcc0928e56a7371fe448789cf244b47e49c54e578ff217fc303938b139239e45808b4f14522b1a722d4c725b92ac62ff860509ea1364aae8e4494b3177c2d28def10922ac2200ca5927ea395c5d88b3f244a21542f484010fe62ee41ad835f2a75395e38a8a5927ea395c55c5301872a0cec5f64e5790aa17a420087f317820d541ad835f2735100642a85e90fe60d7c0288a0d18e2533c1f38e57080212e42a0801d2601551e72c8919123a0dc405b843f040a385aa8ac715157142e62f487ee9f572b8c3998b3493db429c5b98b9515ba2cc423a89ec9b5b074c7d54a7986762b1a52cd58121724fd4425883d078e5454ac1833706b60d7c6e4958514b24e54902860b2a9129666e48a5913923e9c72c954714f20c6c0ff8adf157e0e546d6558596f6) (ReplayFast.packedGroup 6 0x121466b8329078241dc8bb8361064a090c2ff8c35102a204413280c70b510ca63c286f3018e0ca40e582f29ee339bc427861f2a9e386c40c8f09181e05840b387e90c021b042f484d30a892ae602d89951ee24d7455c805b132a3dc49ae9538a71b1cac5d8535d8f0a4a8e378956d0de53dc602d899525464a7c7b883fb1cde0b8459992010ffa4f9c95a923d16fa2e3490f8b2913ae153443c935ca56b2d346a887a91432275c43c8ac7256a2c6a951cf7100b626549c68cff9cde2ccc84d87850de2114c21e8e6f20562d349008a1913ae2d3c73c8879254633fc563538d80b6265473793f4a5732d4c5a7864b29054a7e3c294310de53dc61fd805b132a39bc5af4ab995722ec2722c71516d12656722805b132a214495c85ff0bfa4a7c6fd83291ee137ee2d28dfb0b554ae602d899510a22ccc02d899510a22d3c4ca805b10a2213c95c83fb169a4e34ac58b56a71b153492a9571284d4ae61fd805b17f6265295ac0f7179e2d4a951cb0b15822bf407b8bcea53f55cca9e526da6ba2ca27abc4f70f2d39167ab899500b6204461a8e45248307c43795239aad2554283fc72b16953d5e1fd899500b6204461a884f10a239145998fa90011391602d8995156321449fa499587f6016c55889951a5a1fac1ab90ea9563187caa78e1b10320a7caab955b0779265602d8f1b00b618a431589951a3a26224cac05b07f6265466d954d20fe2d5c75192411c6a4954a9395a10a9a545c7e98a18932b0fec02d93f5254630d46908299053a18a4670835f28ee4ae4123497faa962e9a1fdc05b10861fac1fd8e8306b60d44a9643fb80b6210c1fd8eb92b0e016c421883d18360fec1f988fd0fd645dc3f4897f29d22ff42f58521096e265483394712aca205c4c449959836149c2fe862b13290fee02d88430fd225fc60d883d05920f1c1fd8e6f07ea064cab186290c5631d4607838f13122d3c5a68b1b1602285452ccad50e2a2b4a1fdc05b10861fac41e8c1b2a5a2ff469083fb0a4e52bc40e9561256925aea4d88ec88033d5c5ba405b80b625ac2ef84011e6a542a200c05b12d6177c3f785a50652016c4b585df0b4a03b420087ef1a16296455880c705e6072c379878925b252d2558c33716ba2ac47a28b3295632e1458b8b4915ba49e468c496b80b639144b5835b06be2ac4875d55500124a5a558c84b12fe1fa24b5ce4500b625ac55887e71e6a54227a2cf2f163649b462fce5b20152ac64b5805b0fd21784722835d29aa2d5a4bfc83929fe20f462f87c1247125ae722805b1e8a2d744b587e72a1125ae558805b08021fa42d68f451c8a0cdc94f94c718da43ac0e981cb12d625fca2682ce9563016c2008f45107253fcaaf8ab0a53f4e345a64f459c8a0cdc02d84010bc21fa42d285a301da1224242885b1e423d1419480c70b52072c379876b0eb621041e38b5d166643344e48e59063a2c6a7a2c8f7214a1362722c05b1cd6391490e4f2d8de23d1421d4e4580b6508c7228e6b24324bfc796929f16824e545dd8eb313863314604957ea847016c2008e451e5a39ac17094c72a7a267ca11529f80b6100494f8f2d05c253f2aa4c40f049d53f67358053293a535638f872115cd527617281ef049e092c16b8220a53f55dc722cf2d00b61004aa482e11c8a531c48191d919093cb602d8e6b243a016c200929f11ae39aca4e87ef0b5a160c796927b174e1c7c6bc527ba4f649c2a4ec05b08021fac94f88d71cd6014ca638c6d039643aca888a4d080a093493950eb8192031c69590eaa4f7182c6c88ce924f60e544e48e791f4e3d1c06b82ff202a15b2796cf2d00b54e365ab8b5316be493c305938d1392272c4e189cd1cf226646628eb5117611049be8b590ca21b3c3d78b33198a3bbca4d83cf151e292c2a78bff127642dc12d8de0a53f016c7b8ce6b24e92ac6a638c6d03960bcc06480c71a561264642405b9562016c7b8929b90aa340a852c4f70de13dc602d8ab106b6235c7b88bbf17262f349109537247e209c4eb8879214a0b8459750a5970615345d685af114738dc56d40db9e0e15a4451860d01b53dc62008ab100b60d6c46b8f71171a4d145ca8bed05c22c825f6c7a9167230244ea8d1112ea1dac68a8bec9ee3016c1708f7108022ac402d847706b6235c7aa4f7180b60b847b8447786b6235c5c28b7505c211da700c5551c013d562a68d91240242945a08b3d16322b1432587a91eaa209a852d2010a9a42945d38b29243e4d746458c3ea14b48046c887a9214a568a94cc64b1c1942964eb88791cb2153448e8eed266a4f3456883cd01ee1654382832288ef2cdc5be8a0b152e2de458f9311187e192c4eb89d51cb221e468884771a693dce3908ae888ef294c505920115963e5c07b8e3708ee0c8c2aa949c9ee31004558805b06b6235c6c88bc116922ebc8538b85242e2cc456e8abb14ee28bc07b88b111f6255c2ca847516e61afc57d81ff29f922c63058cd11a22251c6f58d350da21b4c06788628d7f07bc37a84532319128e27f86f080b72ac420086db094632b4425885500b62efc5158a7317062eb45c98b15179a4884a9b854d247e2a444138bc51fb6181c176844905d6269a02dcab1094632b442583550fde16b442a8d9100b62e349a28b391536295c5c48b0726a22e541ca87a91392270c4e68e791f4e26346628eb5247a)) (q (ReplayFast.packedGroup 6 0x13a45df427f9cde37b45dd423196ae2df46fa8b40843f095c32382f504fe08c410f8b39172a1ff43d4882713aa3444a618b931a66354210fc231123e087c5a48ac523ce2cf42a69371247e3dc210fc91f04621a0432390e10a9a48046a58e6f10a249544a3895720e603b410f8cad07f1438648f82310d02191c0cd8199043f15349008d4b1cde214492a894712ae087ca1190051359087e1aa9157043d352e2a690e11a964ecc5d750e1aa6e55e248fc2310c8e2cdc5bc8b850ffa1ea441389d51a22247c6dad0e11b6a1a12870c7fd17060e544da92a10ed643526dacb850c8e1ea459b87fd104e2754688891f16f22e1459b87fd05ea2e0c1ca89ed271e26d495086070ed64ee48e542318cee19d411890e1167236d474a51e79a663a8a6dac84b07ce20ec3e08ac51b6a3f967f28d25036136d65a1924f168e4dc43b78db51451438633a86771bea08c283cc71517153c9e1f38c289beb212c33b86750c8e37d47378d251f123f9444d87cb10760f9479391a49fcb348442583e710760af420e8ce1216a13dc9b186029e4f25f4487912e9beb48044258df517122e4c9a291a5159a0e541f380d71d5632d441d89c9033e0af47d38fe5083d37d6425854d20f22af4a588adb10762ab43e0924f178a251c6fa8957165e41cc1aa8f26a0f315341ca87f9128e1f844ab887d20e603b46a58ad1113638dc02e8b25002a2bba118c84b166e23941f3883b0f3e1f04118891f9a661042118cb7f0ffe294c5058b7916ea212c5c183951d321dbc38f92a104b627244e5891d1332380478c891f084e348c46b8cad04613dc683c8dc29a9715344f849ad95ba38dc59848e580320074472427f96662d3413f89ac942355c49c149ad96be1ea495c496b8032007400d898084ff095c13f86770cea2d343238b5d108626b4833838f169e210c2a68b53158e05544878b1b22ae325c5728b5912d601724d6cb4f10862d4c563890f1636455c82e490f86f2352c78648e5803626b213fcb3304fe2d32444c4fd0a8d09fe3fc880105ea09fc9a2956a84ff15344f88b5284af016c5de88891ee2095c5a286c7176a1b3c5128bc917861f6c5c88b810a9a2acc513827f1796551c59682f5250e2d145c88ad918965464303844926c217fc05580150f9e40248368133193909fe5a294d104fe2cb228bc71f16dd09fe1ca8b91170215345598a2715b24b0c06b8c81189603dc19d8379142a23b4309861520520f24155877f1421095e7b8888900b6145c5da89b700b63dc44448b4517222e042a68bbd17921fe41ca891b0fc224744e188ed121e09fc4728bcb10121dac12b48e5968a15343fc891b13860e544268b450ff220243b5879529ee20f213fc2f52491095e4eb8b45072a1fe45378ab3144e0bd440492df0cb243a487086131fde3ff41e8828704fe352412b45179ee2222402d8b450a2e214caab46eb9332239228bcbc90ff20e545c08b910a9a246c476894915b2035c61886eb05fd142e28b850b0fb1222602d8b81168a2ef45c882f517a6549c36386cf176a2f0c7b8818510024b043c290a111120024378845d03da30d491641858d9e2f0c3638bb50da61b443ed8bab14de2acc5138bc9072a182c40581851392273464e8e791d6a051c6598fe70a67218c460891f22ee139429d844c830b182c1ca86d30da21b1c3ed854d1016312c4e489c3139a39e443c8ca51d6a32cca968fe7087a218c43488650df2230448f88bd03a645dc27284a1089a16540c28533016e479c483552780b62e045a295271ee154b606c860d0acd549e5d58b910a9a2ef4a7ec9f1179253f4a85d2c117ad53f65e5936f27671ea4802488997924d745da41858b6206123d9c7b31111486e940921aa29b279c8a64df39e9a37ca698d4c71a61499617893b2a3df18948f7517f8ce64992149c29313893f8685a917e9b17477c6c54d998f7252348798d89107219ec7f049b790a626dc6cc8ce0a9e71ee442488390cc219ac41d819b1fc3022c389809d05821da491d84f71ca513a67f084e8a3170cec8c554cf8ffe3f4a870c7fd21c114562dc8514a29b1fe48a644338b6e10ca707c8211c1d4a267a69288894300fc25044b5808212d29abd20126ad45460f791508137170c04d44a788f2129aa3bc6250e854c3e85a9476a3df4c3c2c4519b803a47ba7d7c7c51f5d205e0b6919a8527205c14951258b5e4492003c2f5000d531ea799558a73315d49cc51d38046474aa41c0231df93c8e3388f229123154444850139b16404a9dfc5b1277d509e33694cea8471beca9354198bae4c92953d2a7189d4b6e96d8448920f1fe4483517f853e45fa8f2c35323c93f362818fcc944b214c512455f8436157a2c4c6250aed137e26f85888b7b1f8c2de524b8a52492a750c4df1d4145562ba9154a0ab214c82a535587024d8a91fc821247d447621b911ca16b0a7c85a49f18c161fe44f88eaaa2ef15346e186990d4219340d2507781b218345104f7180b62d6a55cc72115ed265638e8bbe87f7192c7a1426587e63862059c0b326a9090e4f8938a80b7016c1fd89951cde3dc4121929f15720b94741907705c254f440882652af6506283bc5e10b4a1fbc79090af19ae0f0425e424380b626547378f711572090c9ae8329a0fe2d52132c44909aa46ac315953284873dc473785e10b4a168c3f787e91e42) (q (ReplayFast.packedGroup 6 0x4dcca8b871508222c9c2a68fd3187d2506598821f15b922c673c856684af016c3238aff160e2c142a6825727662c5a12bc05b15fe2c1c5828b0b0a9a19d433b884b1c7234dc41d87c116221ffc7f28b05162a246c30589c31d65090e5ab8b3304861b3c3ef87db00b6191c01788b11602250412b929f178e4df4ac689d684af0b8412b49418d8e1f6c42d8b4d169e2d546968b5316be4cd45ae48b1960222c44218e832ab238d2458c05b0c8e2d3c3ef87db169a0b845a98a0314962a3c5ae8b1b0b5e2b1c417ce371162255a121cb57166600bc4178242927f0b84004482f85c22c023f9c9d710f22f3a121d59f005e2d341218b010fe60d7402d868103de0b94110824705ba0a6468a47f3805e2d341218257a56a2d7a121c25704851c665b3872b1749095e4218b0119b6567a121c05b0c8e095c12184e985c22c52121c05b0c8e095c12182e1160d090e170854d0ff2090a085c83526fe084419a82ed0215095e5ae8b4f16a616bc58d854d0ff2087c56342439616182c121421faa2638da0c2c7f923f2201a017c2f504ae191c0088b811722289c5598bbd168a15340c286630cbe19848048bcb0ffa00bc10f86c70d9e2ed45128bc9072a1ea4aa38027104e2cb416b801506a6275c4ea821101da091c7d388791a22164c0e992df0ac20bfa10fcb91177a19845e5854d0c8e4eca0c2c011168a2ef45c88b8104ae2f4c10f86c70d9e2ed45e1802f09d21a040c2878521aa4e94970943689d32ed45d5854d168a289c32382f525822f2430592df08fe13a44e4421f80222eac5a28b81172215345de94fd005f2d6c008c2570c8e0044330802f0fb6087c59c8b41166e2d2459988550f52209c4eb8e5910f24efc59a85e90e8a12743f98b1915c62b1419b91f08603187c42787851031087e3ed86610cbe198c32383011bea087c5be8b8d058a2f045df83950e322dac2d88027105e20247ba876b0ef62eec9d29595176120be4e489c310f23314839933301da005238cc7191781087e10f88551a46009a38cc8550bd2009c24ec35f0fe5087e17a8df5043e1b3c3638855172a2f348da8bb9178e0e548458b73277e255c094849d193a06b456e8a3906f24794598449d90aa422caca933a8603198432f864705ea0c0430f884f1c36206414f8f09077a059c5ab884f0fbe1f6c36386cf081243b42a286c50b5a2d3c24e87851d962db224ec6c70fbe1f6c7658b6888132ee43c28bc686032d5c3238661169a1f7c3ed865f0d8e1b3c1808b5f27062d544eb887908122e4c9df8b7088134e0c4ea8d1113ae3e9c17a83951d5643343b586f10de64a3c0e993a505fe2e3c5b685611d950c0636386470cc22d3417a83bf0cbe17a45af9383004e275c4ea8fa71a220c0435786a50d5a0cb45ae82f5072a43343b586f10de6117424e845303a607b40f284bb05fe01cc02080cb026e05c2196c6c716a90c062f487f3066e2d545a78b5d072a0c04563402f84ae0044330802f16ae21542048bbf0c3e34cc69090e71762338439584fd065a2daa204c85516fa2e342a68b4117821ff448d88ed072a2b5406b8d9305f500be12b80110cc2191c0178b4916662154204861f1a6634848738b3f19c21c6427e832d1669102691f922b04ff1ea4803402f84ae00443308647005e187c4278819103a09fc6998e6f19c2495427e8411065a35442a6893f12824efc722432d8bd2102213fcb4d21da2d3c19687fd16bd00be12b80110cc2191c17a802f043e09fc5c98bcd0a9a1ff449f8947128227549df8b710bd254dc4178745261109fe17a86630cbe1984323802f04fe087a196c54d065a4ecc940427f8ff22154323827f06be1fcc2d686ab0bd2014c19691a505ae107c045824c865b15344c3847527662dca13fc7f9072a0bd401390a7182628e210fcb8316ea215465689ec805f2d345a7854d14222d7a008c257043e00440178df516ad03c6579873916d500be0088b8d16fa2d0469d8bbe80231f6c32386c704fe00bc6fa8011148e2ce44ff8b37167a2d249b88fdb1d2d004613f87db0c8e00445ca8b930f523a3c9a840118fb61f7c13f802f0d8e1b3c6a58db10d021b4c368864719fe00445d78bad17523d5417682eb1eb613544d2401185ea33fc900832d145629cc5e6953715b63b2c41389d71fb639e443c8609265e2f3c22680f100210cb690082f52b52182c3d4832c9a97191c5ba8b79170a1ea441389d51a2236d267fcbb7240a312c569402f84fe1b3c36387df0fb6191c17a8b4d005e291c59c89ff167a2d2459f8b430b5e1ea47658827166a3f6c67f9370805f00bc5a74cdf8f0a428448fc37b0ec500be13f87db0fbe1b3c3638647005e0bd49008b5f16aa3b2c5a58cff16b100be5a686c70c8e2d740178b5284ff1b3c33a867704fe212c66f8d4b123e37d66998e6f1c69352e5a18f271d29337e5c78f272349247e425891f0d9e337c1f3883b0f822f14a4a8c4b15ad337e00c801d00362af4a268c4b12f9247e9188f2711c909fe33b867504fe210c36786c702aa2d645aa87850f8248ec41d427f969a09fc599402f8fbe1f6c17a85af0c164e2c753847f139200bc274ce7910f212842c7427f96ba2d3c5a9860b0463312c563421f84ae191c10f8a67174e2df450f8b8d168216bc2a68b5704622f043fe9473123a24fc4b889d51392337ca96827f267a) (ReplayFast.packedGroup 6 0x268246cd229174e2f045dd8bbf272a37b43b788d8934b0dfc699809b24521f8c12189a51616285c52f8aa3175e2ea45d68e450ede1b3c2a692e9152224746e583d507a6194c4e486130c2a36ba4d2d229134a2c5c5e692790c16569c40349a58b5e153436d92ff0c96209c4eb89d51cf221e46888d2f1ada26943058fdb259d2696325854d15222f1204dc37f1a661f8c12182e90136212c1ef882f1bea434c41e8d3723ce239455e801d225e006444d8647289a3f7204dc7e304860dfc04d8b7d134304ec7b9409b86fe1f8c1218d3305d2026c5d38b0f17822ca49ca921f08473c3456a409b8fc6090c36d89a726460bbc17889a5162e2ebc5178a77242e2684305842309aa4b843b58c9d1b9e201c09c86d3139227343028e791d6a191c6598fe701361a642728fd0934b1f8c12182f105de4c8c4d3933526a2269432384d525c218149b1c13919394d463d487e304860ba4592854d104e275c43c90bd15a14cd62a685af0c163bb4997c7a919294c8e4d387f5162e1f8c12182e90fea2cc444f860b05de0bc44d084d525c2327409c86050c8e4b967868adc934f0dfc6998bad0fc6090c1748b2f24422c5417782f1134e13549708c9d0272180c3038f0d15b54b8626a8e8b1b621d8295ccaf1154a2ec2578c71515e14ad65dd8bbf0fee373a913d515244d4a06aa98bb8a4774f5c5db52318c96486e97f882ca3e3504c41351e7905e304c00d5161988e01ca878c4d51ce6501c99d92e11961439e7b98b7ca1cb25dc390897aa1c301bc0368798a0f34b8c744437f86fe401e3f18fe585c6090a7eac787099e4cec9d28e7325c2131c302814104dd3d563c294090de50dfe1bf8b4e9dc720bc8698c1323493b2e61a826725f24b94741c5f9071923ce1748b2086ff0dfc5ab41c38c92193444b886d127a3a843aa874f038623ca71cc82f21a6304c162437f8fc6090c1bf8e391d061e845ac4e39a1362d7a4d4c01d13510dfe5a693f50fc6090c71c89c913ae2d4c1bf8b5d0c1632545af8e831d662d62741ce8314ca19d43df94bd09a620e46348ea7a1e21da2741c82f21a6304c0aa437f96a637245af8ded16b2563c3c28dc921421bc4229845d06fe43fca174e4585d22c9271ccb4d27ea1f8c1218e7910f22c045a9854d158e28a43058b5d1b922d7c32590bd05d22c6a6fac67707de20f26e4c8431b6b419c6c9d47121fd352e1748b269a7718340d1869a95e31c845784cff9032439440d4ca9961a1c545874c29871220bc6098abc905f0bc44174c1385de2ae604a867713da52aa532c3ed07de05524f6c4d527d120be3e0826d29261dd626a8768871319d486984d30f7e302c3028d632a620e243b2470598863c62381cd632a6116669148b85175e429c5e687750c16372a208c25710aa016c3308647161e2c1c5828b170ffa431c41389d710f24efc58185e9093a1d14aa0425780b61984323825716722d0457f922b166e2d246e48411247e1ea441389d710f24efc59a859906a242e22ccc64716721ea441389d710f20cb658c90bd1589095e580825708220cb45ab4411909e5562196c2e10822016c1968b4d169e19845ae93e70c8e4e0c4ea89091a22275c43c8e59152a1b4c3688a0314962a3c58d859901f2218c434914d0c26185444545998fbe16643828e168823016c323832d0cc22d345a7854d2706275413f8946865b016c3308b5e84af2d5c5809079065a095a13fc7f90ffa2f3212bc4110a9a016c330864705c22d7c4179322848700bc1218b8117222ef45a28b1317562f4c2a6825717964dbc3fe827f0d8e1b3c5da8bc3253e2f243058bed1dda255c381882684ff090c12b8bcb17222d149b787fd1702153413f8bbc905f1ff47ea425784ae090c5e9802f16262e445088b4517ae4b045de89ed0d9e2f0c5e48b81175620bc3238a6515712fb63058cd11a2245846594a65944a560a417ca6f1566289c56c87f90a9a20ba51cc83d2a0a20e2512c1ef0dea0b94229938694230b8459649ed97022eac5a28bd725822f2430587f90a9a554421e8ca91b9d261e0f782e508ed228e61a85fe88ef093c12582b90441095e5ad8243805e016c323824304ae1f6c3ef8df5130e0d6c23b8ba716fa2e3499e8bbf0b5e235c5e088a319a234443708cb31d123b8c5d848a393aa0b849994477848600bc4c382571bea1f7c3ed805b0c8e341423b8b9317062eb45e685af2a6e209c4eb887905c2228c5974477805e090c12b898705c2341402d8db11bea1a0436787db0c8e27b423b8b95268a2e3c3d48e110ed61d8c1bd86f288ef11dc5088f55175d284602d864714224cd490d4a119b621a041ad82e5266a2f1c35f8a65137a3d3c34291830336063c20b49ed8d8e4dcca8b8b8b16f616bcaba498784ae37d43ef87db00b62c3c5838b051616536458a86cf0b5e182c5888eed12822c5c8638c94928319d433b884b1c7230a469b425780b6191c12b8ba716fa2e345a08b0f0a9a55345df87f912822f041708fd3266525063fc8b8d0cea19dc42582c507ce20ec3e08dcf0ede2eea12bc2572a9a34144a08b39166e2d1c5a48ea305c23d524a0c2e12a9a341402d864712822e4c5c18bad179a54dc597854d0b5e1ff441389d710f2228a4a0cd052a9a25045ca934516421c545f68b8a9283341402d8647130e11dc7aa854d0ff2485c4a049878ff2)))) (q (q (ReplayFast.packedGroup 6 0x39bc14982f107ba0f6c4c085e11e7e4b5c780498181e20f5e171802501de0f5c1af82e91cd637ec98792270fde0bbc2cd805308ee07b49ac82f113014d669e983db26b126064c0897aa6b34f4c79682d708ae093488f8073057e04e41c649818e3e26029a8cb15165e2b6c99ac33b1cc14c3e01280ef0ce619bc323835f1cd60f5c09d82ef261e466e9b9919b04da0bc49cf84d5184e1da43b5879f2796182c7089258a6471cac5b8530f804a0bbc077835f1cd60ba47ea8053223e11dc0f6807302724bf41ed826d07194bf6339866f25d325ac8a4c71f058937ee01280ef06be39ac1749149244e00941af8e6b2a7a0f5c69182ef00a637ec1ed8405044209326fdc02505de358c17892e1021237ec2d58605008e04e421a86450a061bc2970c097012a04fc04793e904e613d49ee5149804a03bc1eb82e906be39aca9e8d6305de4b8402991489343009465882e92a7a1c0ca0389a0a5c3009417780ef07ae0d7c1748e6b05e254f47ea92b58c8a04e43028dfb09aa010a1ebc35f10a234841d380a7186a4c3c16c83d68527214414980a6a46307fc57252239cb63caa8c5d50f174d3cfe7a481091e7d45fe94a8604a29307dc23b4f6d81ae048a578c5a30b4a2bc42448f6c9e8b3d145b085c715913d162e185d1159513e62d185a50d2a245a077c0ef0423567c5ab41b1897612e427c854681df4fd40d88211004a49d42f08ccd16be016c3238e6b0fd20cdc077885a9e5f402c59940ef96a63f744eb86db0446452492a92ff169a2d5c07785c7158d03be45989ef1f4e2b1c5998a4b16362d645808f4521063cbc6f4906f190203bc1018863072223240ef5149a142074c872c9d7200f3e9c8414fdd94fa2cca55ad4b3177d1f261ae8986842306c40128211156a17846a187c8956b03c4108c02504221784433421186ae00940d8805b0ce619bc433859d00a63e6c1088ab506693e6e044919e8f93002459940f1a9aa03c20d8c0250f9206c27b9c27307193db61928dd18c0a37442ff41b18362152e42d87e88a5f17f429786290a9506c60d893f49e0316945788325021218142ff80971ba13b8e3378673003645fa765cb271d7b1cac58e4e738c5630d44cf8d1d1c8b07b437c49ab8096035c6fc41b38a4618120d8cb4d004a0bc417782e905c606c44d58e730bc203ac75e867303663b2c9e98ee31a3a18ac7224ee38c8e36bc3038c350bee31841e393b12436276ca6a8eb5174e397c5b54ecb85e20bbc8724ebd8bc254f4314902d24d2118c3028435252939ce4d582e905c63bca614c435205926ae01282f105d20b8c61485e101d626ac692953d0ce606cc6d78d1d1c8b0eb48a44daf8de2207c22b90fe9a4b18ac61a8d1d1f5126ae17882ef135530a617882ef05d21fa47a480eb15e219cc0d981090b4e10d43788d1d102620448a44af18b46169421c8917864a18120d8c2e30362245c98e49778b461a542fe4917922e06c44bb82ef134127ce15e824c93430bc49cf497790024dcc878876b0e061124323897716bd25e614f83c492ef200474489c3198a4e0248bc1b11342488c4d3891705e20bbc4bb897b0e3625e24d0c1b12b0226844d3d48719fd268601281b105d20bbc4d087e70bc2014c23b89af03ee01b43c692f928d63db426994050499268617782f11e92245e26a8917181e20446114917a772517474541b18362216c01287e90f93178493a437f9ce64d8c30141b19faa1e1487f8ecb103d026e74192f8804b1f8c121837f01362e34012884b07be20f46fa883b0cea3b8c3e582bd0e422bac1af841f0832059c0d84025813600946a843d788420f74887402581360dfc6998b75268a1f8c012824287133c04405402597122e546998b930fea2e3452b8a9b141e0d9c0128b8f0d9e1dbc38f8eb31392272c4e1898d133233147cd8e7f247a0ab4328864f112e021c495891707ae246c62b847b18d500966998b93172a2e343d482ef05e2009426a92e10ed63274708813925f9026e803809b06fe1f8c12183890f92250498e9373248a38d495a88d706be2bc24bfcab7165e36bc56d494187be212c1d380a70c5223668c482928f93026c1c487c9248a23649b9931d1c8a48a43058807138633144d395168f93026c1bf87e30486214469083a7014e349461a82990f9225fc1af930f08420f740d847c981364c741bf87e3048621440538d21186a0a641748389013627cc2d7854d10a2029c303864b12820d7c14983c724621f244eb887924d91f261af864b0b5e48c43e489d715324d624a0c5af10a2029c30383a7083210841e3819f0f93192c75e92308713026c1bf87e3048639bc3e4884b07be20f41c4882f185237d43238941113623944d089a88f93026c1bf8e6f26e64c7472289f30c1615342d787f51ee62c3c5d8877b0dc23a244ab897113aa272473c87c89ee7192c3fa860b0f521c5464a8a1b14c63f6c5864e45813656026d7c54d217a255c094918a81371f8c12182e30135269e32590a2934b134c30149a192fa182c78644238bd61fa204dc37f1342212c69190e70fc6090c1bf89a110960f7c41e82e90c8e34cc04d8ba7161e4e542118b2881370dfc4d0884b1a464f8c1bf8d330136268442587e304860f7c41e8647282a182c4d287f70d9e1dbc6e749a5962232b456b8f0d1655268604d837f1a661f8c12188d9134a) (ReplayFast.packedGroup 6 0x2db297ecb7b17162ee49038fe8a5af10e409f917f8e1e2ab438550df892e2fcc02d44118022104417482ef05e226848e0870f0e1645fca4182130a4e13543e644118022104442d82f10fd6437c4d3842309164c3c5f9821925ad437e208885b0fd6437c17492d785c60d8286fc41110b60044178842321be358c96b8dfb0de61bc40f28453275d4b5e17887c905de0554048917b890e114c4e350df85e200442ff813f02aa084c17785fd0e1e10e40484e838046112495444f9892e13e463644118022104404c89a71b5e299469285fc9b5f149c291870a94cb0ba475449a78e1a14ac3874977a3a6349462785ff0bfa04e426992691cad104600884111afe269c7aa8976934f299461a898108a649924bbc9a70f0a42844bb8815137e3a0c3b34d7f9a4a29964bb85ff0272347437882ef255125de3c286dd0b531bc422e90fe8823004420885a9002218a461a82e91302118c93194828b53313c2ff81391a3a1bcc3788daf24c613e6a88870e882300448e98d25189e016c9fe87911b5d016e24b80450e1d004601280110cc2016c506894d109220e4532852707af0e1c302425780e218748bd4011804a004432e85df00b6095c3a283d709f109be177804684af0094008865d00b64fd432e8def05de095c24282f1008d095e177865d1bde177c4bb869525b218140a085a9086a2602008c0250fc635fc137801104ae10446c9c85506b6437a137c02504de21548458d7e84df0b8c137459d8d9e1d42160c4cb0a0909be9fa80251b2635fc174859d078e2d74137922916be0b04303820d26e60fda160d41113aa34445ac876f12e909be2ce826f05920b043b484d522bb0bc4a494f63858a1c847b1459da7ea00946bf85e9263a01443f4859d0132457435986ad189e4bf22ced31d004a35fc174859d02aa0bc496b426f84de009298ec0251b2635fc2f48867263a4dce178949308a6260496c93fd0c8e2d7c9c0936393ae21e49accb4d169e2c6c56393218a9a42f298ecd7f004a17a4433859d02aa0bc4177930e92f343844bc530f8906114c049459d8bd2198c2ce426fa61e055432f826ea61f198c3e452fd85de40b422980909b27187c6c9426f89a609bc3108f3f25b14b5e95a845305de024a95ac2ef205949ee3d48de8a4ef1fd441588d11ecd3a6e3fa8e9aa4e703dc563519b804640b28bcd183075e133c3c38ea48823104457f50eb86be4c8279fc267193a1d9a6c9c84f1b262072780c8551a453a8e1af82d903da014c1274e5793021bc427b80729b2b517c5904d7f804a49d442a8d2301e133fe3fa940284df1124627826f26c61802578d2d922f52ae685a86f293031bd414e86f08f931ad417882ef011d1ad604a809713d9167609f82f1021a06742ff86b50fd1083609f942a835f213c30f8e1b19fe029c1d690ff09fa319436093a9035d009601280ef0ce2016c10685e125ce121417883f985de2682106c02501de19c402d894d04190dfe1ef883c841b489c01280ef0ce2016c6e482ef05d254f46b1820d07f20dfc2ce8ab927e50dfe01280ef0ce2016c6e4953d1ac60dfa2ced0d3070e34aa1fccdc9105e0dfe6fd8f00841b0094077867100b60ba41778dc909f2014c106837f013208848cf87e7291a149c295917e86ff19c49f983ed1e6620f455682bd22f1083617780971572395a077c0ef004a08341bf8980841b489c1bf83f9004a016c339866f0c8e03bc69992190b3a03c49bd835f0fde275c2d68fa700a61f2493b8af103a6092c106847695e34d4467491fd24f62cf45688ab5872a32022cec0ef004a0dfc02d86730cde167417092728b3b0d543f78d230b3a014c00a937f011236521fcc02506fe03bc1fc89819cd60d6c1af90ea87f303bc73783f906fe260417282e715e126061fc80ef1cde4dcc4c0837f00b6191c7a28ca926e64c749e58d910c1635fc55a8eab1d4535fe4e189cd198a3ad49b594350d310fe601280ef06fe016c3238e6f13020fe46bf82e705ca0d6c33787ef0b364bf404884d5138e4e9422b86ef23060c448aa93129aff49bc9629285001248fc9ba936b0c1635fc59a43f981de39bc1bf805b0c8e00941af80530f920fe416b824d049e07e415f82c703a61d8c3b58f3f23364ad41ca8b0516162c5c86393bca56b2d045a493710f5238428cdcd91101227244e18fa7198a4dac5c28add162e43c606b82fe9e7f2efc5e68b15165e2b6ca9b923f2612293619d8de887f319cc33783f927a6006c00c8a4c930303bc737837f13023cfa399c96b1ec61ccca4b4f3f85da0bac578d39f09aa43c4381939300de01b43ce49819302009417580ef05c20d541bf805b0fde40b42ce928f25fa0f8419a82bf058e1da24c0c02501de0d541bf805b0fde167400a92fc86ff00941bf867313020ba42f082ef05e23cfa1bfc025130217841bf82e915e130be5118a6b155e30ba7eaca1b14c62a9c6174f0185de0b8c0f986f29bf7140c3cc49a1808e010c2d5437f804a0dfc1eb82f10ce6178417482ef1e7d0f5e2f085a3090a0bbc17885a886ff37ec1bf8025263a0f5c323866f0ce60bbc8cd43d786fe37ec17789a086ff37ec17480ef004a0bbc7ea82f11e020dfc1ed92fc86ff00941748dfb05de3f541788f0107ae19bc17182ef205a4bf4947826d274a0dfc8718c9c9e03009495a953c9bf70f5c17480ef004a)) (q (ReplayFast.packedGroup 6 0x124c97741f5a00e06bc00881f510b639041788483219619cc211848708a6271c9c050cb8d0a47048bf4e4183ea401c0d780111c821a14865917e9c8339040fa8011035e0bc424184d502ea1c0c3b0879f0022216c3f486732782121c2f553c18ce6191c26a89c702ea10f43038b5d278252dc3fa8b5ea78b1dec5aa53c19392270c73c8cc523e2484a720c1f5200e06bc00893811c821a04865c2f1238139060089007035e191c94886730b32424c4ea8d1124ca491424384392796432c0ba41f580220b8c80381af0cc645fc8c4923b03ea0bc402384350dea074c32393c10d5239043f553c18fde390619b8e40a4771ef4136876905e2135402351898cc64f3c351c019090507d60089007035e198c8bf82e325220b0c1788047086a121c21c82b90d4607d43c99245245206bc32391892476201c9268607071e180c150813900e61a9c28242b9857a0ae438646a78d4e1ab43f4518993863314849925885870afc161870c8d4706bc3c980110cc6401c948917f05c6191c109870d057a0b0c1788047086a121c21c86a30c0604e41c093c10fd60cdc029918904914f0632386a90d5a1fbca20833700e60a848c4c1d31c832d7c87290928d471a8c7205007835e0044532c5290a5a1c2a24ecb0d17162c9c11c8ad284df2e5458b8b3104722b720d7c2ef035d095e24a8dee835f09bc12b81af013200444d38daf0bfa181430e92d90282024c248843b0e16148424e846b1d46299224ec8550bd212ec24e8050835f09bc0d7801104ae462404c89a71b5e17f4302861d25b205040499007092210ec385852127820ba410e53c1887a181c0fc9229042a2d74a17805308d607b4379876b0532201c12789c9066e39e472c93c1169e4f146df53c1a7822dd2a17c5e9097608f43f75369970a56945ca518989a61eeca5e92d90bf9095e1778256a00f47046f7425784ae09bc0d7801127020b8c7568047247210d421c84870c3a4b649f48605012a504ca1789810f26401c42a9369223e46240fa500784de06bc3c9924500221c3415e92d904c2181c1719229286a0a840e981f500a6093419b8b5d100e401c4e45435812a4d52a17c261012a0b8c15c8213205a1e4c0fa935505414e7e3d18b6ca0f741ec5dc425785de09bc0d7801104ae2bc4a1782f1273e120c3c484d5003a1ef451e542f8d6a52aa756c1411d5a313a449c8930bfd0e8603783a0a82b2eb42d78b928b332f1c5dc86c90b31502626987bb18d109be177826ea5e7149c2918e1e84df09bca0482f125e6024a756d4a51d595026177826f0022504ca049381027e0044302843924c9502609f9408a82745fc04588fd0e195026008860509aa4fde1788482a7671fec9d953f38f461fec3b686c927671d3ca148eeea61f043496bc1b5033948e62fe85ff027e45fc21c80468a5f4c3c5d9426f802209bc14982f10a5e4ecc9f992d724724fdaa02c48b1f094fde00893af196230162488c04a7e702646b189a727e637ec37986f1038e13fc13993f6a7e71eec177870b092229029d9c2ef27660044137829305e214bc6b18dfb277a4ebc970801d05c64e0424381f71ace4f5e1af821305ae091a9dec6f1270210d493253b38a5e0044137829327661c0c9cf53b3a73e327409c90e30ebe1812149c29327632144691452f80224e1c29752bf97522e3c5e29495257d4ea65b18b671bda2db291cc1cf134d39de6e18b068f9339dc5bf452f802217f429787c924c939de5d48b8f1cee2f123e4c439270114be627801108920bbc241c045008e1c3a208c851014d09be008841104de120c29782f10e0632c43e4841324711f26008826f0a5e0bc42088cb109061c0c3e4923985de358c9d791c1087613d432290e327b609ca3e4c2f10f9228048dac01d00362682297c01104de120c20891b5092a168c2f0852ea36b18a404d8ead05de47049c04483989e17fc17482ef23824a52137d3a90c0e00441378099012e46d408a87bb134e122c2088a6517e60bc4241843d16be48045ac87fb16aa1b2491c8b4ca75309bc00893879b5e17f28dac26f082200448da92d7270e12449325387882214bc00882f10132025c9c393c3196210ea9c3d387012514be00892d70132025c314846b05de0bc493294d709224f0c29752d78826026c38151b584de4b5c8da538797e6359a96bc099012e4f0c2fe51b5802209bc62784110126269c1078d6684df4b5c208801104de1c0c8da9387273f0bc43e48a01271f007498ec01b008e46ea8dac41125ae09bc3818607236a491492c93cb12ea3da44e18cc521261caca2d51b585e2104400887c9140200748da426f802209bc98e9387a702121c93253818e1e1c2c16387cca63b4c7424b84390bf94c761378011263a0ba42ff813f003a520c9a0c2130e1d4c76932801084df0bc400887c9089209bc8ddd1bb268146d6806849726821ef4472896b113646d48d28abd292e182c2a687f51e094b5e98e801125ae026c174926527024e0e2439482a703104498e8d66a6e71e8c5bf486b90d62eba98ed37300224b5c04d9265090e4c74387821327d1026e31490ff186a18ac607826701354b5e0088c6325ad0de65a68b4f16a62d7c5808b1b158e192c1bc53758fde12bc12652d78bfa17fc96b926498c750fc631878d103d4dce2088328a63b30d421c85f90e1631843e6530f8e56) (q (ReplayFast.packedGroup 6 0x3aa286ec6750cee49927cdc9810dea409c18281cb0afe3b4606182f29b934d541778dc905c60bc4241845913021bc4813857f21c2039a64bc52f27d120d633a867710690996768809c82174d5408582650fde11642b791e30192120c0e789a724c61c3a132c10b26aa25346ab87ef0ade05d42fe867500a60992085c10b14ba260437887eb204e210c2bf879909ee4c4a52ec94d06511cce42081931ba2449c30242df8f865612085d355129a0bbc08582e313021fac178902d204e507c41880530e1a4fbc33b82131f35042e085894d26aa014c33a867704cb359c3f5883122723e6a085c06700a6359c9aa8ddd21ba25348cf820f05e20114085852f0c4e48e2085c6a307de04fc9874067a6aa0bac03387b905da0ba452084d51eb6270464b902710862974a444067a6aa0bac085835706a2019c17693b30905019e085935504ca355c17480670cea19dc93182df00de188c76d93d926061f9c8ac42df88ca51343e2889880cf5104033426586a20d5c9aa82e905be1f9c7b1915904ca19dc3994265a6aa45647b1941f107a01c4036826485bf0bb48e3410ba6aa0bac02982df05c20bb424187eb08b240b4085945c85bf4d5416f8d570fde15bc0ba8c0b106b498c8bf42dfa6aa0ba402982df0cea19dc3f588351062366c9bf515987e244fa16fd35505d625348ac87eb10861e4c9e182df05c20efca0f827724bd4bce9798db8a78708548cf52f3a7864bcca2a545f9302507aa2ed41f03da093c14c86f8a8b7564c5dd410b8cea19dc085544d8cea19dc00e5441886a4c12a1bc047036150d6303857aa85f19d43df9466a85304cc09e8c9d2a760bca4f9cf9b155a27ca110c2e504414f66989857a8b1b272468888790b1a3e5a9aac94d26aa49d49dec5e71cc5497692e8ba6a71f179c6665355929a4fd2974cb3310fe2c02891cd570ed120de1fa8837032639446e850eb939237ca7c4c35701e13bde891838c929b212c4a68ef71ec719d46c34ef79096253489991371a5300649c7494da26e212c4a6801f05de34a400d86751072149c6dc4d2990960f9c5068ef6929b44dc425894d019234a47b186751d9220e4311955c9ec7212c89b894d019234a401080191ba2198477bcf890fd2179c0784d299e4e006433a8d28929b44dc77b8675012613444a68db89def44dc7b1835f1dee43742f392e91f130d7c42583e721d60b5c41e841f02ce3e227b1d1371ec602449aa80f0a7671164816535588a2179ca9591c6a26f212c33b9136a5cb1ef489c52918f7652e2932c49722fd48ee636902d03e601c42315189934e122c2a0942ea00f2cd43958b3e9f472cd47b9c73915c526a66d7843922fd0cd610a83570e1a120c38788fd08720cd44d48f209d272d645aa8e070d924eca196cb39166e48ac1964e558ed61bc492249a98fde1aa43f549418f7a1da2449c6050bfa058ca704293802206bc149867707de37d44a691db141a210c177813f07de19dc04a82e30bfe224c6b18f72852725041748292928306bc008884b07be25044a6913f141a4f6487986470ce219d48d289a91136239400d801913362af42a6860b1d66272443c90bd12f925fe011801b092e1f147c3429385de0bc40d7897f0cea0044149848322fe0b8c00e8c45086a1c34720c213205936a61f6913e85270a4c0d7897f0ce2390433a80111caa1f1438682e3042636a272ad4970e5625aa720c1af12fe19d400881551c371f147a8809092ff06bc0088ddd05e225fa6eec3ed1c9125fe008897f035e006c3e18daf07ae21026d4c5eb1de525fe0d780110d47120c29794131c920072297c7c309221c2a149c1af141a004433088491b0e0fb4923801d0d4507d6a148758835f06bc0fa852f05d2066c6ee82ef05c6063c339866300220a4c1788da909aa05d48bd897f086a1bd4378902d193a42d41af90e3082e1d747d1497fa90610ce1af8fe2852706bc297867303ea37740cd82930cc6025c323897f1c3611b424b843902ea181c6b195310ec21e7c2194e1b8a5e25fc6ee82ef2956135421d846b02e925fe29782ef12fe52aa661c7f51d26209a219d00d08664f2c3fa882713ae275443c8d111c364bf2219cb95175e2f345b98bb90ef610ca235c4ff08d525fe6ee84d5035e14bc331801103ea066c14981751ac654c43b0879f0c0e0b8c33980950c8e121c387843b087a0ba4754813b1a4625fc5ca8baf162e4b94598497fa4020d9c72088270fea2fe46618b15176e25fc5c94e4193ae275473c8d111b7e52b45c58e1b8ef625d26eec1af0a5e19cc008819b24ca07d414980970cc6191c9c0846d090e10e480681750c0e358c6fd93bd248a16649e587c91ed21e8c6ee452f8a5e06bc0088e1b14ca45fc72086849c37004432f917f05de197c91d91888bf717ec26593dc8a5f0bbc00881af14ca504c94882f1057245fc0fa8047219610e442a852f083a1aac3f4452f83ea447c30e83810c0507d617781f505e2401c0d78e1b027e066c047852f013634f2297c1f505d206bc8038e1b0ce6198c00882f1011e025432387cd27021c3423684870872087480681751a4a181c31490ff13c609442978b95214e2ebc72a8b728a5f4d543fd852ea6ab424c5aa89d51f1e14bc3d18c669c37004417881af0906432c8bf884f0c3e10e470d93550c054f063e6870c83eb0bbc0fa4e418b36) (ReplayFast.packedGroup 6 0x3ccc33885fd0bfe497c0c98daf01390aee04582ba8af319c404c849505be46cc979426580b619c413285790f861f1439986270c4638644f68752987304f46e849ed8326065caae8dd11972008c8e0475384ca1ccc312804500b6022c2bc87c50ce21f0c31386231c32409c303883d10be1d4c2d585a3233216b42b8931f1ace0d6495d47538c4a181c2498dd114ba04f42d280470b5a0bac172931e8e6715e4132805b0ce217f42ff8d572922450c0c88cb90926011ca78807105ca507a2bcc26500b6022c3388f330e6615e424a852f0b464c142d6923729d6181c4f645798ce21ccc0458045013a4564312925e84cb016c0458671008a3774174826505761f0c7568579204e188c31283270ea637d41f7813f10be0bbc88f93dd23820a342d585a30e1e03b40c585ad03f2105c19b87e51362307418f87db8e6a2c723a9c7c313d631148dd457985de48e215dc6711bba011461c894b013a18949c3408b8ce24c1c6769419018a064424a8493188a011c52e92471e65019e3ed875280b70aec02d861b0cc233b4606844923b6064c24b808b1225016e15d857900ce336415d805b00ce476c96d87b9181a45922bcc2bb00b615e48ed92db260a476c91b8cd98f7220e48ed8045204e1894a5e915910be1cbe1f4809c8af30aec3dc805b008a19dc4f2857921b90aee15d872f19b2186c6e4930f0bf93366957872f0576016c0229159261e17f43028627204e03247758981012e116493191cb19b23aa4387530f9b5e23dc37890e11cad4abe15d80450c4a17f44f0900f9b5e23da397c2bb00b60114397861b19da37242fe84bf1aae48dc41e8e49108221343cf87c31e2e5244a5489b3027a403c2d695210d79403e6b38cd908721c3c10a8b5b1c13459c3f2472f8576016c0228bdd261e181c81386230c4a38246ab9441260a4abc302870f0046224c41e8e49295209dc42f83271ace1e4c10a900f23061cba704c045261e189402d8623204e189c3038bdd05764d2c3cf87c30f8a0c9c70c8e0907d2359c3c982d926fe53c4011843904ee1c3c10a93eb0e5d4dfe7908605295204f466c843b0e1243f4397835928c93826022832710be20f40c98605097e47dc70489cb16b2266461993558e6a2da29a5d30f0c4a181c0228bdd0576016c4f6522f90820b7ca094733812e1cca4f6c841078e20e4022915910be48bc1f4809d1b5e27b298fc72f064d27b63028db9024a0b9c4f6872fa3ee4b2c4e48d590e5e1f92987c2bb008a17f46ab89e0a6071d0c2ff4cd999b2023a397d41d0e5e4bea807c2d9082e08d415041b3808a4564420922f201e3aa470c8eeb03661c42974c023039653c427b86f6a4bf17f404c809511ee5242807c09703260fcc6e88605004610e480751598f8a3924875c83907ce217a78bd24f1f1e37cc5ac8c3316a937ce5e28823176d372642295028af326a43859313086a17c42bc42bb80ce359c15d897f8f8a44e2033c6750cee25fc033845921b90aee33b8675008a0aea64bd31f16792a8639a8b7093db4a245e4405b93da016a520c6750cee02724f5cc05003925361778068819b409c31186250bee09849ee885e80b7016c41a80cd04c920d622c82ef27ed09966ee93051aae325a066c83500b7016c19580cd1bba011430d8ced0bfa04fc6d7826486570bbc37889811f9a4ff49fb40cd808a0334171832a84cb25ac13290088657016c022894b0f863ab42f891c6864f2dbc3958bb480cf198433b8675008a260437a90dd22fe529c0f9944d188a44e202dc06700b6011433089e0857739944b582658e5e525a02dc3df0cea0bbc81386230bee4f741788261289a016a033c661008a019c066c5f10b11019e02286750cee198442f82650f8a0552022d35500ce01143388efe808b019c2f393550fd2210c7318d45066e253452080cd0f721c2c3868487064e073c02280c305ce15ec4f291db078e2d749e28b33169e2c6c56389eb21990336520935500ce35144a68f17019a1f0c16f904906562102066cf1700ce4d542f38e630fd2210c9228a411092351419b894d1b9211449cc8dd10af6181c81380cd027a006472482bb271e417215dc793077e2d7415d90eb03a63e9ca478b32819b179c6a28e63248a37249cc857b0c0e11446e88125249e0cdc25a82eb039e0b94387846d151e2ccc5a98b4f16ba2c6c5aa8b59158e2c046f992bd25d243ac36480cd1386372c43c8ca515424d2a78bc06726aa179c73187e91086491452088491a8a253433a8677106202746e484511e2e3e6e04881cf0e193c5e1768d45013a1c34173821306c1372619b85e70aee15f431180cb0a8e12f485792e916b9290603385e726aa1fa442482ef148237246ee8f17012e1f0c08a4f179d5a12d625a8451008250da25ac5770c4612d42a38487096537269aa82ef00ce179c3f486750cee20c404e810b85e2386a033d35500ce19c46399173092a124c0858a5d23b63c5ca094a5d9e4213646e8806f1a2d042e9aa867122e6124c24a85db05de29047568f4880cf4d544a6806702161ee45208dc90cea2974931870a9b931ee48ed82df25b6459252ec10b14824d543dc86750cee27944bf809d0afe4c4c061946e94834d544f6c7b905de20bc178942f148251344f6410b80ce4d544a6810b14ba37247cd845921ba0b7c6e8926324ca0324387809521be))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4942ff8605281a0a846e8856f19ae4c6c70d84bb0e22361c16f884104ee08ec95243ffa2ca2d6a1b6c05b011a117c0228bd707fe189c13c805b011a116c22880cd002a01148ac836d29761f0c70c8dd1027a0baca97436d808a016c046845f04f2033400a8eff06d90ffe00a85fd011a23dc02d8e43008a09e498d94bb08be03341b6ca55260d09e602d808d08be01145eb808d002a18942fe88f72636016c0669399016a12ac8b2845f0e220b7c10a905c811b0054a2f808c83a307b4123408d808a2f5c02281d1176a2f0c4c98625019a49243968af713962664364924f248a005437d915904f252ec046879f0f861d3c80484bf07e63c8441e90fd10bd09e602281d100b6005477f8b91176a2c4c5e189930c4a033492489c90e5a270c65289cb13323b5472c86c9168a2f245d5924f248a409c13c8b2d293615542a983c9024a181425f875706da08e456c43c9968a2c4c5e18ab314de289c9449319078e0f241e5825b108221a43cf88eb112e0b4429a87d883a301140e88bd68543148c21c8dd083a300540e8860519ae016c77f8045132618948ac80cd249e1e4c31190270c0e386c13b8df30042557426c883929762104291885f17be10141ff90491d820a8270dc02309b253c429192349be700540e8860519ae03344c9862300b6515424382f3238a3e1265ad2451a223e3c4038df283a301144c98625002a4564066924f248a181c0e8813d003203043e1857d297616b49bf41d1932617e402d80151dfe0334312924f0f26409c30380451b724ac498f883d23960bcc42f81cf17be074438784af238d2f7e9228ff11c35264e00a93029063534c0c9884084c31f9499c91f4834701bc265808f02850336171805b002a033422f82691061033600a804503462f0c5da80cd04c22f5a418c5ff189e04e488d4261808a2f246ee894b0f3e1f0c804813f0bfe181430384bf1d66264c61940cd808a18942ff9477019a17f20d1c04517ae068c31292450c0e005402d804505d23bfc52a826123ea4ce43f289b31a22201c3fb8729176509860d1862523ed068e00a85ff027217f462780452236033695488f72636148c982401580b6033422f8261002a068c134c981204d068e02d845f28022f7c2bf4015808a00541308b451cca0a8c5d58a6f144e03343388647162609a430390270c4a09e45e48a5515b211fc0d18cb484d3016c22f86750afe4c4c134802109b213dc6cb43ad8ede272c4cc8f1884d3016c0228e411ded098617180cd1062005406682f100b6117c2bf87470c06011473283ed075a09a44d1843904c239069608b5a802b00540668831a04e016c22f8980802b016c066845f0afe0054a00883117bf395c989483185c600523aac71d05890056066805b08be15fc065867117be1d1c3018cd70eaa4c3c79c88311c822fa477b80bf002931be1a491e0802b31bc00a8f8498df31bc38e87538ea62d0277bc45f223643846cb4e41819a016c22f857f0e8e180c41886710eaa4c3c79c83ed05e20982637cc6f13661c743f28be3067a2ca2637cd11025217ec99c82fa84c3117c1d6826904c23cb404848318cee19d402d944d003245bc26c4755819a016c22f86772582477c4188be90dea1c340e38c6e80cf019c3aa43ad85e20eb2637c70d1c8204520d1c1a3034306847ce4c1994aa3e5c56c40cd808a03345da8e650e5a2bdc5eb87c5008a44e473240cd8cee19d40668d3e884f109c6378ea0819b011460c80cc875b15fc3a38ef6819b19dc33a8d3f019a0b9c1d64ff1a41a01f42dc8ff0875b011402d936d075a033402285f500b62f5c98f92cca6ff47dc8fa88071392430e6ac93390fc9033633b86751a7e0eb43128671008a0334861536d88a202446cf8bd6a187181c927924514aa2f5c89c870d0436386e7dc87e51366344440390c2819b01141f680cd10750eb633b86751a7e0eb41738045075a2f5c02d82e51c353ce621c8f38a69b2f14a4d8b46a6972f143648bb6a63f121c21d43ad875a4c7c06491e2a63f030c2bf5307a49e47dc8fa933919c63444926839524c14bce784881e875b0eb402d804525e611449cc80910af612ac982d23517ad4bce33a805b22de0eb4022857f2626136421c802317ae2264179516f80de116c88d43ad8cee19d41d68d3f8e52525a1d6c045075a2f5a2fdcb111eea2c521d6c3ad07da016c022883b10be457422884870e2610ec15f85fa875b45bc02d8d3f103e43fc1d583ad08b60bc49fc516f8f263c7c17183ed0cea016c979930509b245bca49530588b613dca3b8602a5e7008422893f928ee3182974cc1320114aee0f8905ea55f3ccc41c83e910bd4a9e6e38d34a4bf211c7e551bb8c4a19dc41792a705de5134034405ba376016c022927ca473217ca7f4f5385b23d4a07ec0fd18f146ee02d832aa183347403990c1103d459642395029f230fb441e49ed97762c3c5df833d26991d4e5878395177d1cce38e8bba86571c7439a8b6a857701145eb42659e3e3e42045c0131039016e02d808b0ce206cc30d8cd88367476c60685ff0326504a045c26500b619c404581b30576409c312930f13023c842b785a4857717f42ff931b25d20324a4891c126d906ce33882ef05e2268422c832a8117016c0458671008a3ccca4682bb0e66189c31186250366456442f870d041e0fa48d4870a8e67) (ReplayFast.packedGroup 6 0x19d413c883117122ce45c9873516c61c3425d821b246520c608587c11b36042c00a867117a61f0433b867510621f948bf92e505863ee43b484d523b120c66e482798216005413c43c3887a271a13cc73725ca2ba2085c0151326042c008884b2265042e4c986710c8e005408583c3177a090c13c847997862f243fb8b8117222eac5e991ff0ede45d438f89c9139621e44cc8fe91e321c5423c8c42878719c4418810b07fd059e20c841f223e460c14f8167078520c6338810b002a2f4c323883112fa1ccc38e8ba7177e4cf48ba89c9139a39e443c8eb51bd60acc34d810f15a925f64c9810b2a1509e642383e7074e09e440e4831802a2f82085c6710f8a042c5c887370e1a084c575410b802a264c89a867117a619dc33a86470216493c418897d17862eac5e4876f0c16201c4e488791a7d25f641880150f8a19c45e9897f1eee25f4386821b04263ee24bfc6770cea191c6aa4831932644d408580150f8a19c45e98b8116fe2cdc5c18f9912fe1f944188d9b283525fe3b780150cee19d44d98d11136a12ec582410b932644d43238c6f12fe2f0c5d58bc90ede1fdc3058807139a3ad472e810b16dd25fe6378de31eee1f144bf870d04360b8c7dc4de398de372600a86710cee19d43238bd31aab26c41558d3f9fd23366236917e98df00544c98b8118c304ec7404bdf82ee043c54449e5a9362cca4c9c045002a00444c9897f20b9264e00a80110f8a19d4338870b13261c3410d8213042e40b493184ab1de516462a685909327005400887c5052619dc33a867109761c2ca0990dd24c644fc4d486f11302210c8708dfb272501163388015008a264c4f28fe494834d147598b9293cb2fa44c9cb5b008a25f633b86750e6a1cdc25d897f15cd20c633b8675002a1cd45b084bba2fe121c8ec4045808a2d6a1ffc71d171901165f48b5b0f8a00543388bd30c8e1c3410d8213008a26c4155935882170bbc0854265903a099440c4279986a17dc630423b96f20acc5c441b3812a0264a0991da828704dc6aa408d8542181202dc3ef108101167dd87e4802b0234330805b19da178c00a80c12049005600a808d0cc233b402d90411b92186c6068449028601140d98e4723b6023402d804520822f5a0d9c0890036011c4898bd6828702543e0827902850236022808d00b6117c0d980150476016c046845f008a2f5c33a867700321f0402d89e5018615ec255870a8477011402d808d08be08ec0d9c1b317ad0ebe9a9940c8367005466c81b28477011402d808d08be00542288bd70f723e6c520408d8476409c4c0823b002a02340228cd917ad0db65c98adb162a2cbc1a48de2861334fc80442bb812e134c6dc4269a1d6210211dc08d002a112411d943305c620c4a484143812a20bc0a1423ba606023600a86750cee08ec04685f504d20c24a26808900360064023891305750c2600a87c113c909a68138627297e327482f87c1269d023611d801504d20234a00857f2626133c03992bb057509e6037806d147a1e7426a9330811b08ec04686770cea011413c8e65157a34dc4be94a118dd09e600a823b0afe4c4c26a8279018602440e586f4860f2efc5878031168109e613482ba84ef4ce471e8ac084d300543dc8a41047600543dc857f2626030c26a8f9a847719dc33a8015008a20bc8f38e65289a022400c804712261d52046c6770cea005402286251fb246ec98984d5099e023411d9401181e511211dd25f17ae53bc0b586dc819b030c034408d8f72030c0348d9f0139005602d80150c3619842f18ced0bfa023447b80970a821aec35e884d2871023600a93f100b5005602d8045002a0334046823b08be09da11dc045019a005411d826917ad08ee04682e1011a011402d8015047650040668b4517861ffc1d78bc906da49148ac8bb50d9209e430386231d6612ec4e5879f0f862664804874f097e264a13cc04500b60ebc2fe85ff286648dc2bf88f9107a217c1728309060e268c0d18278875f01141ff423b808a016c11d845f002a0334046827797ae016c22d845104ee189c1d78e1b05ce49a2475c23704390ebe30283af027a20c6172808e875f3bac3024277a01e17f211dc08d019a005411d836d05c209da1b6c05b06da09a613485ff106252421b6d30f05ca4c7c173848284ef01145eb804504761e4c066924f011a500402d801522b23bfc52a836d0c0e409c31184bb0f3e1f0c70c88eb075e0fa441e8993097e17e470d8cb52aba09dc4d9810d0fca06747c984152895264e302813d263e0b94a9748eb808a08ec00a9159019a0234a00836d0c4612ec3e18e190f3e016c77f8a5510be382441e89b303263c5c25f8604897701148ac94011072210442f83e913d60b94173952e86db08ec066808d2802016c00a80450bfa17fca1992370afe23e441e885f05ca0c1c18481a32a5e09e620b87c7090e0b64a41423b811a033400a86250bfa12fc7ec804500b6229452a923722ca2104698879f05c20c248b3881f0ed61f944d98f8f16aa2ccc5ac86c90ffe1d3a046c01500b60114046845f08a20db413c8bd722b208eca5d87c32396402211dc04506da016c00a808d08be2ed4589843d17861db436480cd04f249244e4895117ae3bfc5c891590e5a2bdc37681dd03a6270c65289cb1daa1e4c5e48b450ffe2eac22d8451165a24742aa85530792)) (q (ReplayFast.packedGroup 6 0x1a8c058804507d6228a478cb1b11e22b1a351cbe9016200545e986a3169e539c39b8b5916a600545a6854d16ba2c6c5998ae51d9a182c58091d115391ffe9598be48d4702c442f80451b0e06cc6fa86a2816302c4a8587fe9aff211c1bf4977851e09ca3ffcb5b01622fa2184c1391a3902c60d980450612211c75c883d1b0e0f7c1f491a529ee44bc74a801b003200744cd87ff01610c261848b5a905f0b845894309905e0c2402294e71bc635fc5f78d8f12ee31126f1c2e1105d366e01f803b21b2295a417cb5b008a06cc18482df07821a8c6cd882f1afd37266e3886301f2441a6cdc9771aff1cdc5724d558e6e2b82351c01900361a8a417cd251a2a20bc2ff49ed8e6e2b8a4bbcd250bfe04cc68e92f3218120be0998d1c8783539c5ad4309808a06cc00a83c107de0c246da8833013a04544bb8b5b0f831cd439b8ae686130f041f781b306120f041f783270366045233ac20f134d0f266bd8fc715ed0f0602288410f863ab41e483c105de0b8c6bf848308a64ad21e0c3c9008a210400a81b3061204fc30282a107810c263e183088793011442087c3107a06cc19382ef079204fca5585ff0c0a226421b8811102a1bdc147838c87930074932432798860c9a0d9c015036600440228293079119365ae8dcf169d0f2604a87c51c920fc41f3922e8367025402280150c9a06cc5d58b91170220bc5e4867507ce39244208bbd0f822f0c93e87f722ea1dbc4e589991e3212fc1e482e912fb0bb46dc43c987ce21043e08bc30ede1fdc7248bbd002a2e048ba89cb13323c6425f8605024a1e7c2ce89c3194a3b544e482bd013202545568b2d0e422bdc4be8b451e4636e47908255015e169483784af07923bc45eb497d812a12ec04c8ead2925228e42f883c905f011433a83e7114519d60d98b5a8977008433a4269966e171459e41d1802a2d320d9c04503a21f040d982688943297464282638b4a12342f941d1808a0264417864d0366098c04a915904d248e455682bd09420bb46dc88f7097607445eb44bb85d602420e8c01509f612ec2d185f3096e01441a981d11e59128600a882f036601148ac82790c9a098c91c8269057a026404a8aad18de2f8438e897d165227b439489c91762356466487e506822bca131d15907fd06ce4178045094206cc1318bd69a7f00542f9950887830f0466b8d378bda12ca0d9c04503661282418cb030e562c32250c82f1062011425094ff108e2fa2637c0150b5a172497385a5090a2972621c72926a92f7e3958b5490631934022821b07fd20be38e804510620bc400a8ddd105e193404a8b7d171a2e9c2e2897d05d21cd44e48b2916d6356482286750fca47644e3c33d17c5226661a93fc8ceb1214822464d854600542c18899094219d45de8243105e11e65e48bc30fee2e045d58ab314de160c23c91ff22ea1dbc324864d139621b44cc893d1d423c6233ac015008a2264250867517c21c742c189c70f8209a24e3cbd3012a02644be89c91ab21f9439b833715e609a455682bd048e07bc587918715a9264e3fc86e092ff23dc72b497d974e2efc8ba8bba922719347174899802a160c2508899048619d49608be89147211c41e4263812a02643e087851e9e098c8d59315114522c639b8208913312840228831177a2f5c38f872116de35fc57b48318942011433a871d0e6a1cdc5b58d7f15e519d62508bd68ce3335c8d345918e522c9a25dc4391b711286022821b9c92025404c9412808b086c33a8677008a006ca268019008e00548bf80108437011433a867704360b1438e8e6485ab0b8469b421b808a19d433b944d02a3006498e410b81121c3a058c01b0032005447292c12222525c69b86c9067a2f42022c671002a042c0228011016243cc425815104362d4c2d78b4e8437042c0228015002202c4879884b0ce22d3c10d80150c8e19d433b810b105e011400880b121e6212c0a88b330ff215345a9860b22fe11b47f489570dc22fb45aa42b380760c8210dc10b008a005400880b121e6210c4258b5c82a300540228011021602c4879884b169902c600a80110cee19d4a094045821620bc33880150162090c1ff810b043605444178671002a02c41218bd30c8e15345fb80450c162f5c36d82e117c609e475589f108fe272473c88791a5e12847f440458216005433880451dc202c441789950485086e085882f0ce20054058824307fe0544085882f0ce200540588243008a3b841f38bd30f82191c10d854d0546265430582790ff20afc3f28f1117ae0cdc19e834317c60b945f68f4f22f2255c4b88fe9056635b434c869b01f614240cf8a89082e051c16a8072857f182c2a689b3136226ec6ac8cd105563ad40a98deb1fd20acc6b686990d3614245ef42798e3a2d0210dc10b105e19c400a80b117ee090a0a8c10b105e19c400a80b117c2090a058c01502160114770867117a61f0441782a30c8e086c5378ab317562e445c08bc90c160544189889908da09e44e489cd1cf221e475a8deb0b221a6434d80b102ee043c29a832084f30b8496f4151905e2d143fc80151702182c3388b910a9a29bc1518647165a09e44ab897120e638dc34c869b01f614d4544815302a222c213cc82f168a19c43fc87c10cee19d4688880725be1dac25d876304c60afc8d584971225086e022810b1dc219c43e0882f0cee) (ReplayFast.packedGroup 6 0x2c62868c451909026e00a80b10136088412187b9181602c404d8045002a088412181b30e5e2d6a110c0b1008a0dac1a087bf21a620e411083e510bd08861a080b1008a06cc04d87bf21a620e400a836b06fa23c4202840316ea2e245c98b39171a2c843928ecd0e522bac58382211715100e02280b101360dac1a0837d0f7e06cc41c90d3080a100c47883c709a600545e98995157a52f43ca87690ed60dec3918e8d048e0b947dc87e5060e1bd44d989b1087a33446888c1d192e32cc9f04abd97ae23c6058809b0682134c3df8abc86fb49ac8694341802a0dac04d80b1036601141be83410eca0ffc5f0871d177e4e545a0873715e645446448b0e868302c40d9804511e21cbc1ff801517a602c404d836b06fa0d044784c4793ce50948a64341808a06cc397801517c21c745d38bbf16822ca43fc8ecd161e2fb44d987e5068227e68a88af28e5f476c3dc872e91e32fa4058836b008a1ee48cb437d816206cc02289f917ae02c40d9804523b61ee404e83c707d223c45a7436b81620df41b587850f29302e2698abda97a1da4391870c86fb0df455e92c1169d2af6901837d816201140d9837d1d721d945f449f997ae1d968ed87b907e602721bec0b1008a026c00a8bd306fa1ee41b592c10f0a4a7c850935d0de22f6c21e845d0fca26cc6688be11b7e181ca6f437d813602c40d98cdf06d702c477094e682a33ddc4d88c1d1fad026e05881b3008a00540a8809b25d21efc2698c0b0c0a358c09c916081370dac80483ef013505461be80b1008a054423cc7bf1295054623c83ef008a06cc05881510ea91a8e623864488f3011405881b302a21c7471c436b8f7e0dac41c437d808a02c41be84791b6a20cc04dc09b18c50df602280b108f221043c2837d0ec6512436e4479808a02c40d9815117ad0dae2698c0b287e2044133876482a3476c3dc83ef107202742699409297a3a9a058c015008a02c40a88bab17020dac12191ff087a2f245c88bc30ede1fdc6e786c91c7a2ed21b5c1510162005455e8bbd17922f0c5c88b81175647fc23c9175010a272c4cc87150d4505460a88015016206cc022836b13f20f9442087cb0a56148438e83ff17a62f842a68bbf274e10f469b832a93f30dac058801513f129061a1833d158108861108cc893f32f844ca8bf70e662f4c8ba89c91ab21f9438e8f1113e30d0c56a49c78fca271c78848bd8e4a2ba21b5c0b1036605444fc804529761f0c174924f06d6378c00a8bd31482182c69482e1259622f44e48b071ab23fac6f98aea917b15340b9860b259627244e189cd1cf221e46528eb51176366c39b8df315c62b7c4f8907715ea39e47f3945920de1b5c45e88630a7223048bb4df3842a2fbc8e5910108723c82520c2e905c22cf45858395081a2b424fcc01517a602c46f1836b157a37cc022872913f22c845c78b8b148227246ac930f0fca0d045758d150bfa358c6fd49f9802a2f4c05880451bc60dac55e8df313f2493c70d8e2f1c9239045954e49808a0d0c56b8e418a9a182c54e843d1c7b4c3c4c086f1295e1e62717cbd30fca2fb44d94e1ba49e1ca459f8b271766298c50d8aa725560f2a4fcd24f008a005450b8a5f15462e2459e8b2517521ca45d283cb06822bbc5f28d15261e438428089f887971dbc2a687e517a21ae44d989b10daa1b5c1cc83971a2230741558eb30c2637241e5904e9be7493c45a860b2596272473c8d590fca37cc70ccb21067a2c1a6f9c60b002a1534a6d9339285922d659e8b2517522c2c1ca833d11692af602281510162252c3e1804507be0bc40d980151be634a2299c6f1130237ea1b5cde3008a00540588bd303662e4c5d6836b29761f0c55e817305d2493c5a384e9178a29cc5158ab723ee1b6c299834915b514ce2a687e517a226cc36a86d719a204a4484853320ee182445e80d10ad20bec1c8805f124a1cd4226436b9bc602c45c9804502a22f145d6801517a606cc597836b05c6493c5a391f71c36181c304860d1c321e7c3e18abd296238bc1a08af9264e2f92717c1730a9a29cc5158ab70fca2f444d989b10daa1b5c7c78c1d0556372412a877300ce12fc0ba4e19816201140a881b31c31386e00a8bd3016201140a88de317260dac59791f7036638643e194b11c360d0457c8be51a2a43842808645264d386e3f289b319a236fc21e8be50e6e2be26e4c88b1ba621a46e480f90561386642083e9022a2a821b5cb2f0a9a2f145d68a7314562adc58a833d0fca26cc4d88cd10252242460e82ab20ee244c70c924f168e4d3436486d50dae14cc30488bd01f2034405e836b28c122f643188691ba622f412a839106eb04ac1ba45338fca26cc668907713763ad484785331b7d386600a804503660f7c4a582f10f862af46f9c13f0bfe358c17792e09bc7054400a80b117a62e0c5bf8de31be60b845824df3802a1dbc6308b3700620d245654de3802a2e0c5bf81b3163e1c144f280970f8604547cc49e5802a2e0c5bf81b311ca1ca45bd89e50c0e4c3c0ba49e58ede1fdc403873513922d846ac87e506820b945748be508a60b9c88a47058ede2c14a0d803118c22cda351c7f70e3e1dbc382415196b62d3c6f98de302a2074435180b10a9a493c1708b5723f24e2c4e18b590d9e27926f9c0b1132a054605886a30366011442f8d87107a47241f981509bc7))) (q (q (ReplayFast.packedGroup 6 0x54008852f134e042c63682ed2a21074600a80430022026c04e930f008a17f43028d631bf604cc25180728217005414980111ec6212c16f409d802a010c0088045013a07447fd810a83a3026c0219245013a44dc00a829303472d349278b5316b22d54364864c832f1b246e5416d8872125a085d1370651027600a8043052600440d9810b032e212c419816d099202720cbc10b0086005400880451b0e504a0b6c10b0086005400881b31066045400a8043002206cc04d8045196227ac149810b10960fd4419816d1c3e4adc00c8dd11b7200640d184d882db00540218293013600440d98045196227ac085884b07ea125c291897c8217010c00a80110366011442080b18f8634a204dc015008600440228843183620f43dc80b106fa01140218843107a02c40c983f3226e026c00a801118361ee46c3829303664acc41b860519ae108c66d8f848163026c00a8043002201144218d870366042a04dc015008600440228c1b0f72210c41e8c4503260232021c1b3008a005404d804317562e040588b4502da2f243fc860b048607448048197190a3c8c8ea810709aa268c5968ad905ca09820e8c0150f7e0aea0cbc197008602c404d81b3008a40240e88043165a010c0588b45032e2eac00a8b8102da2f2430587f90136011456c8d3f090a4764130cb13072a0cec110c0d70711065e1218015013606cc02291db0f721254246809d032e0882121c043175600545c0816d179202c45a287f901362f0c1308f23097e090c5de83ad22e9090e121809b01620984022850c84c3026c02280b10666090e04d80450366010c804837d1e661e7c00a8b8102da02c41218f230f9612fc5e18bab179245d44e5899918664c3c5da42438086026c02281b320120df479987cb0136011400a80b1091a124c52e82218be616920b6c16d00863b845ad416d808602c404d804502da3c947998839108e0984110832f190908867928839108e0f5c5de84890a2d05b60218045013606cc804837d107a211c5ad40b185d2010c0d9804502da02c423c92e8816305b404d8045129602c404b85270a560882058c045129606cc058416d808601140b642218c0a0504822416d9afe2d6a021c09b008a010c0b682211e4a52ec12144c9812e12542bc84c91e450aee6958c0d057604dc35142438136010c04b84fb04851436792870a89f70884022809b00860cce24484951a7d0886174822082db010c04d804506660ba4792883902da134c80f416d808a026c021833305d20bac04b81b302da34348df84c909a251520b6c0450136010c0b6833305d24b041eb80150912148c24785fd1ce603c21ebc097092a15e42648d0c866705b496080430136011411082619e4a49ac79942218086026c02280970442090e4818c84844314ac29183d71e6505b65eb804301361a5c24a87c3190a0ccc04d8043092a321404b89028087026c0d98045054205b460982430086041c64281d19a7e12148e54043802a100c022809b02da06cc15082211826090c0e891d51e4632e426a8191008617fc1728607138e26cc6888260894310f42b6426189f609e20e8c09b008a06cc150816d0442304c121826103a20fa47998d3f090a47644e389b31a2209e4250860709f71c745df8eab161d128624291430bfe05d402381910266133c3ad85a500e612aca7a41d182da01140d9809b0542088460988a325b6065c0c98c850b4a17fc8ec85ad0c0e074470489b319a234445638b5316ba2c049c587dd1b85100ea3f8acb0b8a2b421fccd63068354c48d5426197ae090e0b680450366026c15082210f724aba110c16d008a06cc04d82a10486088413092db032e391c64285a5186a126425589810681098602281b3013605b412182a1002a3ccc41e8ee104c20d04850929f26ba1bc4229845d0396472ca6f89a1285218ac08192d6868308845eb42618eb64072110c0450366026c0b68243054200548ed87b91b324b6c0cb8e47190a18a4408848d08c6527c193416d808a06cc04d82a106fa3ccc3e58045013606cc150837d06823ccc451816d233246b4880895c82db026c022801503660a841be834109f63ccc110816d04c23c8c65c85a32636064452e85f30bfe008c6b18dfb0e1e12dc47586f884c30884022809b18de06cc150837d0682228c1fc8493091a47648fd816f04c22a8476687da84c3493c45a8bac82df1cd459a416d8442011404d8c6f03660a841be8341002a228c9278f330f3e0c9c2468f23197212fc0c5819114ba17fc26586070c8a32d40b7816d13661f9413083371f260c4420b823318f50fe600a8b8316fe2c7c4f2870486fb065c0c9808d19090d060d9809b1e661f2c1a09199190a0dae17582ed23810d060d9809b1e6601143e58221002a12840d9809b1e6601143e5883d108e1e7c1108c6f0542124c7918cb9097e4c6c0c885ff1c1230d44c089b31f1e53945aa94e316b10a8600c91b4848750fc3c6826705e2309c1fc4221813606cc0228ead04863ccc11080b18f96026c02281b31d5a090c7998015114602c409f8dd10bfe008c6b192e084870fbc923801d1341088604d81b3008a3ccc3e580b1027e18141508cb9020e01140d9809b1e661f2c058813f107a17fc40886052636374444c8815071a0a3c37b82510542168c2d684bf0f3e35fc70489b31f1e2d64033876d16a9) (ReplayFast.packedGroup 6 0x1345e68bc51cfe275c6ac8b2f0e6e1cd457c8b7108be02745f28a40809b016c04d832f0c8e0f2c38e873517762ca45b58e7f009a275c2d68d5915aa0d0c3f243cb8c8e0f0439a83cb07ae2cac57e8e7f2186275a1ebca410fca26cc4d88129198a39fc588825316d90f2e2d68589106a47ba1e0cd3108b20b9c1729110875b1c745e0432f802a016c1979267162e1cd45b98e6304a616b4672432f802a34c422c918c84a7117c37a82531fb1016e04d8647002a016c5e18bcb17922ed43fd8e7f0d92275c197865d06fa0eb2197cbc3002a2f2c5da87fb0c8e39fc4eb86c917ae0cbc1d686730cde36748bf43ada0d22e02197cbb5178600545e587fb0f46191c73f89d51f1e208c25f862502ea275c43c8951165a1cac19783270cde36742ec8c9925e2368405a80bf09690cbe37d8bc3002a2f2c3fd87a31f1e208c25f862502ea1564633876d0d92191c3428507084e1bb40dd8b91144e251c2aa842d1831016e8fb805b065e2f5a02dc09b06fa187c4298d270cba191c1d6872917662dec5c592fb00b639fa1d6c01524a10df6429861f1dc90cbe1978647002a1ca45dc8bb3164e2e945bd8e7f0b8a275c6ac92ab0fc90cbe3128647002a0c9c3948bb9176639fc4eb8d59255a0cbc339848d0bb24bc44528da1016a114498b432f97aa1f92150cf150fba244a04dcb5b17d2026c5ae409d8fca1cd42d68e6316e1026e1e0809d01362d6a022cb910a9a011204dc09b0542197432382df26c64dea16fc01516bd0a8600a809b0c8e2174aac8bdb16be4dec4eb8d590fca17245e982438cde12349c0421b969e16cc5a6409d8782026c00a8db510ba19741718b5b0c8e2f6c04e821b13ae424a10dcbdb02a335644aa87e4813b191c00a91e9214e2e543f289b1055626b204dc01523be189442e86a9238647bc23091e30272430202dc9d71ab23dda022d0bd15b1010e5c2951d1771005604e805b008619844248839002a00447b18a0d0136011455688fd0e1d027602d80430cc2353a04dc043002a016c1498661002253cc5068849046235cc41c8f631ba20234011870f043a336c41b405b81360274021866100b628e45ad410b805e20ba04ec2430137016c02186610136310402d809b008619847018be91e4e509c3aa409b80b6026c04e8043109a026404b90d307ea0274021866121a64b6c95b409d89a61efc021866118d22bc4302944f28e9026e02d809b0086198404e91db07e21d9204dc10b0136010c42682de8137010c4268b1b002a010c02d884d0cc2476c1e387b9169a459c0a88b4e80b7026c1508f630086198402d883929fe149c29583d70945016e02d801517022f0c04d82a104362f247b18b91177a1e84367854d0fee1dbc48e899713920faa04dc05b01364024021942716b50a8602d8243808621345ad405b8086198402d83ad0542090c79288388487090c02d84790541090e02d82a11ec60ffc121805b075a0a841978801249e3d8c38e80430cc2534400a8a1f15562df45338b41165216cc4f883ca865f016c1508f6317d10a8602d809b008619841978f8106fa0a82197c09b00861324197942716b11326264809b00b613ea286cac519022bfa27dc0430cc21f2c41c44c98136016c2868043099213ea286c0430cc25344022815489f74694a138b4e89930054021809b0992198402d883d04860eb427d9427282513ee2d98801249e05545998a8f1496280c58d94e707962f6c3ff93ba89932394a138b4c8947245c64244799ec61cca1d6c09b00b60eb21f5c7f7008619849fd43ad875a010c330837f17d10f5e1f5883c875b37d47b18d2880b7016c021884d17d2010c16fc661180e074202dc05b05bd0cbe00e80190036266a16fc043109a2d6202dc043109a2d3c021884d17d2090c00a805b05be010c4268b4d0b66153419782e106672c041a48ac6865f010c4268015169a20043308bdb16364eeca738be5261e10f47b28a9c85bf0054021884d169a16cc3b78a0314962ccc5478801249e1ae41e592bd05c22c6a15dc71d15a909863be8f6080b7042c02d809b012e1f0c021884d022a074639a8b4a80b7010c04d866103a21f2c02d875483a3026c6948043027e213439481d116a9090e121821b132a010c3308f63107a52c45ae4243808621144268b5c83a3010c3308845261e181204dc0430cc2026c11882bb002a090c0e88f4d04c22e045e18b91177a00bc2a686cf1626246c4e187211eea2bdc1c78b5b05ae0d641f3841885771b0c7c042618136010c330823117d20f9c41e42438086198404d823104364a32118c7c51071086e021866129d1074604d80430cc23e420d9c40d15a9026e021884d01362d6a085c043013b21345f4409b808621345f480430cc2086a022c6771d0d010e00a80450366010c0088293013602748ed87b925b620e442581d10e16042c3b28d7304622a148ec85ff03a6181c5ae8b3316362c0453c82ce82170054008848b021508c60218015002202743dc870d03663aa400a8043002202743dc8293008a476c96d81b31072212c1fa870d0136083c5a6808f1c8e0b9c3038b4f16ba2ccc1188b0083a30054021829303660114008809d23b61ee441c884b013607446b9870d0bfe358c38187230ec507463b284d3082652bc948409d808a010c00a801101360a4c04e930f0bfa18140e895228217)) (q (ReplayFast.packedGroup 6 0x1f1a644c625035d25ae2ed848d1dfe147e28f81b091372f04443c01517351e563bc839b1ecd0b163bb897481130a6416e4047910e1e5200eca890d3500660aa90090036007400c804701121c7438782c4910f30f4443415582aa25ac02087d7113525ae00e801b0032120c020889b0bca3222020c0190036007464b896b09061a2400d801d0032011c02081b10bce322264bcd29229132260088ec4990b178c31790f498df154c36a894698d315f427f8e6698c711b47cb4c45970a182c5e645a18b4206648bf4c4194ca45fc0cc85a6986700545b248f185c20b9448191c111e130863958b6486d70dac5f74c1990aa56aa609c4590afe42d437b4c0d953e005455d4c0b8c962f565988af1802a2c8a48bc5db228215ec25289171e0619cc2d14abd8e16124c6c18a85038e08d491d4ab18bca409253acb5f14bb00545a84a4180da190251cd3cd165d28d600a8b96941b11b41a749e5971215345bc49c78c9636346458fe89347429c00a895c93434f9c599499b94ea2e1a4becb99207a2bb24b6cfab167d25762e48b76929b4f9c18d494b8cd2177c2d2492f89fe01ca48bc4a5125e025c78149139dae2f34a9b882691fb21fc59948f18332168a451c0bf0bdf176c3f7835f0207216c6eb40bf8bb6375c421884f0fde33341ab88f1017e228c08186370c4a176c2f78a650d0606642d3849308ca23f22f7c5db22e631cc24980c708ca471a081c8a31bae210c2ed87ef06ae213c47880bf199a45047338103086a119403785ee8207169c2d18199020523ae037807101ce007c0fb48a39bae210c2ed87ef06ae213c47880bf00a63334428891308c2116448b8e67129631cc2d38529114607b40f2807301c23d22451c45921421bcc8288d1d0f22228c070868311d63d224a5d33f1e06079433a820f012a42849e048f18bb61fbc1ab8dd711e2244c22f84a5122e399c11ec23d1e05245e78788111f51244e6eb91411e1e204472248fd8afa030c8e348f19562375a475c09505ba4642472ca19166522d63fd8b9c914702d43128fbe894b176c2528c72847b025c0cc892f22e5040e78181090af6008431b8464817f44b464c8eff017e040c05a86830a3e14b411e91ce9133127c92c4887903a1e3408d485f80222e8a420c1c7200520de178894c90670f045a447ff8ab228d468747cb9cf6207c1d9885c8f873d145b385cb15a11e5640d88190756046a3b2c6d7128d1d5685a915a8e5f41eca94472596922ce458c8b3d15fe3e7c562458f88720c866d784d8801b21b4496854d20e6163c190800d08f91c165c290a70ad11be639492068d4721e439492fc8d2f093412582d903ed19fe6c78bef07c623f233bc48708a612da330c0731a3a3ca2326c67f002a1a122e4c54d170d15e61098cca8a5f08cc3874517a58e11745f245078a6e2e8227dd18312da01ca264cb73096b1ce457d44a3909e206c40c863318b911e63f7842786be2d7a1fac71d17950fae6478b5e87830a4c5d1432f80222cea129c0151675036e0e789a70e1a1ef43ad81750035026e5a2887f1625016e2b9815f0e8e303ca1e404da98a46aa022c09b00b601345968bc9136e2eac06d8b81213e2e0400a8bcb0c8e2f0c73f89d710f22cb41978045002a2f2c3238bc31cfe276c75a89d91daa275c72c8fa7136e2eac3d187fb156629bc5138253177a1b3c39090690ce619bc80482a315b20cec64080f31cc20e3c1428d3b1f3a0f046ff869887833e7434c87d90c1230aa197cb81002a2f2c3238bc31cfe276c75a89b71756275c5b7871f0e7214ec72f8bbd15ee1a7c303860d23a60cbc00a86730cde432c804941305860ae401080c904260b2c30190511cae01bca78432f97962f0c3fd906f10f239645378a270c8e1a045c893d10a9a41cc1f590bd123a03e40d286d7184101165898045177a1c845128af6808b2cb432381790089094e00a8bcb0c8e2f0c73f89d710f226dc0bc8681065e2e4206dc0151796191c5e18e7f13ae3e9c5e489b707822c4c06d83f515b20cec12943f596de1c7c5de83d70be10fae0b983d501f61a14191852919350f5e00a866f0b364e0206dc625002a162405a91ef23c6482c0af8d1c809b016c04d8647002a013432e865f0cc6036c4db8bcd178a2e0c5c994991cfe275c43c871d1fd233645df40dba0820df4550404d8c8e005402680db179a2f145978bad170639fc2e289d71ab20f2e3f2824386862b6a06dc04d00b6026c32380150e3a1cd406d8b31164a2cac58f8b29163a39fc2e2817913ae1a045908879065d036e39b871d01b60ecc1e5824315e607bc85582e5018633744bd4243802a05e434093d105ca406c1d9824287970ecc3e0824397ca0b8c85590511a4a4c4a06dc71d0e6e1cd4121864707ae036c5e9817917ee17145f040db8e3a1cdc39a82430c8e036c5dd8887138d036e32383d70db605e406d8b7f16222e3c19e8f7713620aac1e540db8ff639fc4eb89db1cf221e46ac8eb50fca506c19e83431c32366c4fb8b0b0a9a2f3c89280f9123a41bc36b88631fa2036a1ebc5c9283a32dc5b64243802a2dcc5e08afb0d7e00545b98179172a2e149338f7713620aac12143cb8c8e00540bc8681171e0cbe9e89162848700548f4864702f21a048538b9527a233ea0bcc015048505de8538913172902760bc81770639013602d8647002a) (q (ReplayFast.packedGroup 6 0x207c947863b1d7519b633680188e7f008c80143af969232743c3878905ea1dac2ff84490bfa0ebc09281370eb61d7c2698019239a023c1e393b724dd10262048afb277a29c2204cb4910ce2cc420486f10de6118422c81d303da0794039808f01c215ec3038639179a3d24167440990ce2cc45a486db0e7e1dac2048c9d179a0e544da89c91f4e2e8c313857b01960bec7a4c33b15b93ce637886f327aa26fc799d11d0a4e1d8a796c2ef205a0bc422c808e9e5320d48164f25934e1c3c801926323353c8e72781749893312458b4f2186ae3c663f587ef0d9b17a442d46c78d8e1b341044f17905223448664efb8ec6149c3b347018f761c0277bc49514ca45ca16ec2b905b90fae21383ea9de72da438a8b6a9de32d3c5808b1b1e1a2b1a775cb651dcb1c7c5cd4ecd85262d421f6cd891d9a0fbc1f680189d9b36247664ee185262dda766c83d227e19ec00c463b85262d4414993b10c753b163958b9891b3447c42888d89d0b1794742857b21de3b06070808e9d5b00445cd4ea98ca24a9a627c449189e023a753d2292145244e4898bbe9d432c944b48b3c93e7467c04a89f29d2b117c8a54e8d831605c2743c4931ce7168c33285a18b4e16842d145bd8b7a2e4456c85bf16dd064e7398ad90b5a2ab47318b6f0326113a742cef5233939ce55685ad1cc6064c2de4e718de61bc40f8846100e5394e07286310af5064e17381929c8b2b743d18ad68807100c9854aad955a4b0c2d68c419882168a478ca6522fd064e4788192955b4b0c24685cba37a2b645c085cb16dd253e04c87bb1ce103a61728e4906160b8c074430b89ee394c72240e985ca0d643f78d0310aa0184074850105ce023c21d931f1f1903a61728e491a06215406f806106b22ab406585070fde16b4972876b05ce3d6c185808f01d21e7c036879d17ca114c21e8053049e0b345bb856d129e3b543ec8b650a762e5a732c80717993926681884b25ca037c03081af05ce023c2f684d502ea140c8d08aac9c7b0f7400c4db9a382324e38594d72701037e17380de8d471c344d387cc81bf037c1d983590d4642ac693850309f6324c78f46a381be01848d08d2683270b948e085a681bf211c06f819305ca0b84173879b23824e0404b8a6518ed136e63e8db884c7098c2d541939022064c3c2848306b20c2ca348ec283c73edc4134193a5ca303c1d983590622078c17182e7221a47042f6870f035208cc71e40df9022214c4238483076601841ac92c309b6303c3c292e501be0c440f182e105c60b9c88685ed035205c40c98133082e3ecc5cf82331c921c3c3868fb708da1e7c351917c81bf018424184db0f0a4b94607884725862044429835902be037c0b282e505c60b84185910d021a51a433e8fb3173e39247db85ed033a0f1c41589d71ab2391e3948db9a55a1f922f6c01913523bea26dc4db10a6211c241806106b21dac2f692c701962f940f782e305c20b9c3cd8db908a6498c9c04db9a586025c6d78a65092236e4385843b1f6625745cf879f087a114c029824f059a3924723937a9c932b745988b95170a0d0c07b80fe9c8f275c4ec8e791daa15a49f287d88bdb3c7caa2879689b70184241878f0f1613f428088530bda211c26d84b3090e1e6a660c7290e5d1e6e17282e7275d136e193848390a2340a14ec729173102461ac95491a05023e04780908127275c61f406186b20b94173848300c2024c14e84590a021e6c27d830b19810a76049806117ca1e4a049c06105ce0b942418359191e024c5f28e470f2e0a7426d4e4789ee140c98f8e4689b71e5c16c824f048e014c1098487263e1c2c6d787cd002a136a049c35908b2140478f8797053a3302048c09301220062723c2e705ca01a4693843b10a647044f047099dae26cc688880717410186030830b05ca0394071835909063304384807305b2093c0298487263e39163ad870a99831404228807300a63302384d2e509ee44a421d931f0e12014c1254061a5ca01847e08aac9c8314042bf4aad86b23ed4963879c80c30d647da8785181e0184787831103c60b8c173806906f615fc228843522461c3c3dd8233155a06a471ec1710326105a71ccb3106862b72717c1330c05387e88f83dd083931264d18b9526d231244d64d2b90a6338420d41639a56134c33785fd02c61eec20989c1181e54c270dc099012e04563dd81149c332e5400a8b86852f106c20f8fa1052d37fe4258cac9beb363c00a8df39d0a2e626f1c015173d374642691328cf319e433d848d2152006216dc28d05b532ee65d89689b43355c2fe81750c9a435c28092909b3b4c4c8f986029b33178c87a4d7f9b0612343cf870f03f237a26b9c1c70439353e3fe8a749a7f1c8c3b44d37802a34dc3b187611d1a01c47294d37802a1e1c3c48e531d1a1da2694c67b0cf2006267dc86722ae208410a8bef134e0bb4175902b19f610d421c898116a234a440892d910b534a62fe81750d52432a686d027291133ee81586f1086a11645f78cca99cb00ec01e831f14850ad641382b51055337e2dc869a8b030044591430d9a8a117c64890af097a1acc186858099bb17043f24cd98f0a2064378898989fe2622664d0ed1991332e0088b50999341d483f4cb78e2a2e6a31ac81d0c6a31d265ad26b107614b441e4c9b8a0215da64ccc211731325e2bb857b0a02) (ReplayFast.packedGroup 6 0x314325886b299a2cf2062cb21171e2ce49a287a31b5501a603480c5186a10840bc83b90a8e07ac1ae831105ce46822a3c069084205e4008801505ca1e6c1708efd090e359a27cc2e5209d108606286290c3e18ac61a8069002200540d787910de23354692805109f229942109381036210d44cf44f9802a13e421a94e1270113e6190808f01921812210c68114ca00649e893810e1a10d48e5821c82f301a40088421018a187c5aa860707de2d645a68ac716a62c04364832902f22d3c2a68f7088430314314861f186a34844288ce105320fb41ad80c50c3e21440348d231a66163a1f6c4210832063488743798e722cd20bcc1791ff509964b18b58818b13e417384f9018a032430140c597be0994427801500d206bc1f684f90042004425f854729e2136429285230bfe03142d593a30e2208544d08379071e207c3b58e9316bd0de6034801506f1151e27b92f287db13e40348015035e0bb417380c90c0617fc80d9051214909965ef84f9004201a4008881904ca5564a388d1d0fd60bb419083ed06c1099640c881d053e3c6c5ef8069002200540d782651eae1e5c66d81750a0213f46498d010a8d324e034801517be06bc1328c8999b6359a5efc069002200540d78d331a422144691881d1a4e3c6c0288ce118ca140427e817517be4e147368eba97bf348c2a38d231acd151ea02908b0d0913e60348bdf002a06bc9c9806900222f7c27c8a650bf913e6034801117be3224649802307da014403784f90a8e34c473681cb18d934c65ef85fd17be01a40088c891926008c27c81750c9913e60089385109e422c27c4c93811e180c0ba85fd02c223c453290670926324a1f6c06900220fb430181750bfa058453290671927213c3264c8997be322478f8e23103d32265ef8069002a06bc9c94bdf80d2004400a81af17be207c690830f09961e6c7844bdf80d2004400a84f7061d163e00a81af27450c3e187912706410c3e29387cd29e202544d442f182d60a6c18783bc839f05d4532864c80d30bc481f88510c4a163c9cc91e3016a399c2f38b4b24ea2f7c312845908c2400c86081cf026e01a22c7c2f1207e214400a8b5f1c0e213c5a98b590c4a0fbc2c491411fb2179c5a79313169637b425f89d51f1e49d44118b550dea34c483880c3039633ec17942f18c4a0054171841105e232242c48fd90bce1d1c07392750c0601bc177858f19253226312841105e2478c09c90dd16aa1cac5a582ef08a2023a1f7c3ef002a49541498c890bce3a0ca2d87fb243132261f780152452495464482e3052615dca4080b4a1bb118468e9118a1b32d643fd8b5ea1af2c443fd8b169d070fbc00a9255052648a41778c8905e2023c86b843524d23a0c0ba88f0a1af023c00a8fd9192610e46ce43efa01222d486590c316a108c641e8d8704620fbc00c50d38e722d92865cf311741430e42180a7138a0f7c28188d8a17b43dc7878791227940ce3908aec916b22d45d14f4d96ca3ce639c8aec9e0b2f345b98bb90b863c12333c66710713aee004896c860b009c56240cd8f0a332c81990a11e9a3aec2ed87ef060a072c0668837016a3ce275dc7850de242849ae928f05c63aea7a6c7850de2428422c8457086e4d741718f4ca14f1c7c5b2509f85d6423e176808e99974ec41f680bf199529e653c8b00a0bb00445bb4f4985e20bbc04743ed817e417417883ed011e2fd48e943eda0ba0fb405f90330c76124c3858ff105d21c3c9a08f4921050fb642183ec9e933d243c284571b4642942825083a11e1f3404b8c76a0bb4ec405f905d0e1e1c2c9a08bef17e63fc4029935d0066423c2d58e5120bf031c047505d817e12342498c6d03a607bc82e84950e1a014c4f9833706ae420c4768cc50f3e417a82ec48d017e124c6368235191e41743f7505f94ba417a847d19527a141c639c8ae4a0bf2d7c47281af16a141766658b5120be2b942ef8015035e2ccc82e82e50011417e5a885e100a6417c0198328a0bf00545af81af0bc2417c8388d2519f64d7417983d7019217fa838c5e10651417e5a591d317bd417600a81af1666088c2ef8009209f0b8417391c11df941265ae8d91244a2d32822c4970872008c7ad503d958a174459e502b9166048280fd311170940760048b3aa037180c2ff85251ca21362286cb190a1a2cda807c83b033620e2804d15f173926264c488189fe317842468ffb0a5a1682234c84b08d13fae41e83e900313f9600a8aec9faf116437b4fd19f0220ea7e3d07115bd3d861728f6083431a6c0d086989f832ee400a8b989f7f2c1c584864b002a2c5a710c0f7067e388471b47f38fe637b27ddccdb00a617ac42a80329c930c9498792d90c0100ce1ae81ef1a2a093c14c803291270d6c46b81af00a63e7c0f78d1517ca15e47248c6d150a4a3c9e888930f993ed621e8e54806707bc019451f8a3e168a0d8c5e11cda12346c1852103613eae24991d89f3f008cac444a3909e128c7cf83bb1a393e860088ba0908b0b943a4c2e7011d046e3a483b90776347408d4749908a3e7a08dc11b0e913e7e40d881d0f22046a336c791248119ae335866c9f3707e47924f9990863e4641e883b29a63e06296864c9ec710d477e4f6185c60b9c7528437011d3d3e4c387ef0dea12c40294f4d8ece4f544df90ff0c761b727a4d35d21421e1417190ff0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x5442b86970f2e1e6c09c81470ed60f1c006838f071a1d7c1748f490c06181c0c1858f04da4f4a2c7cbd30fca26cc4d889bb19a234441558eb512ea2c5c5d78b31172a05dc39a871d1e1a06920c1c3370b1e2f6a006c2e30d26191c3c280150d2e1e5c3cd876b0f9227244e189cd1ab2331475a800d162e2c2c3fa860b0b8a060c41347c990123d9c4078c4517f100361718693002a1a5c3cb879b0ed600341d687c91a262fda3e4c33d05d23c42006c6470f921fd47b389c91386273443c8cc51d6a209c3cf800c8f9300548f4823b8fca0ba4933400d8fea209c15a94430e6a1eac006860b0b8a060e3ea8698801b1bec8c38a5f16ce360c5e98beb171208ec19e818300191e6e6308b4c8f2f327409c87890f2d1a5e17187850d26327409c8789175a2f2434b8b830f2f409c364c60309aa3d2234bca73002a2f3458a8a2b0c8e051c2e2869705d22cbc19e87e5136626c44dd8129198a307475a91690d92182455b8a2b06ce051c9a882851f911b2634d8699013a14d47ce8285266a2a2234bc40d15b51a4e64e813919e63d222cfc54d0b6621ea2ccc5b30a9a3b3c7bb4115822a00622c7c503083610640b4829900e516361d980df103514261e98f7b105906962dc8fe91e0e337c34c80b9034a1424460892708f90afe2dc89b1057e331415a454985123f3a2a3c0df1a29119e0308d14884310541d58c3d1e1e206220ac81d0c7231d200ec64b1292334473c8cc510f625c40a98f15056a0072066c0cd00d10cd601184931df90b760cd941285a7409c2bb857b23c6116c3e342c181ce0b041af93f48583031407387ef0bce489a0f5c71f2719065e2398f8a81cf03140348015035e179c2f2805301ce336c1ae8df10f26216c2bc82d3049e0b9c0f59027002a023c0cb82c10afe10d42fe93d10e150b0681380e50ae601cc602854905810b4e00a82d9081e409c351823306221e6c0cb8d9c81cf03140d785e700a6176c073835f03ee085406281af0bb6179c02980e706be07dc0fc801524b2176c00a85e50bce0fbc41882dd0e562b245b18b1d27520cec16942dd95a641ec5c59207164e0cec41382d381ee0c3a0fbc73f0d2d039e06281af0bce17942ed806907de0cd439f805305a609240fb806d002a2d7438690030e1e1e7c010843501ce15fc3039259248a201c4e18cc5275247c4395920685a70b7400a82d30d4504f61ab813c866b06bc06281f9042a2c0400a80690bb617945ae83ef0b5a101419a8b1b0d262d7c5258a8f16b22b1c5a98b4f0c9603dc2c6831f0f6639644eb8f14880b29e458d43359636176c00a80690bca2d7c5ae8ac716a62d3c07b8c95061f396c18f4295964a302c5904257866a181493491c6835f03143f7835f00d2333400a81af0a95087e3f487ef06be216a0d7cab10347549430d948082f33fc46c1413d8cae369414a81f6818b087c00a81af00d20fbc09e817903463c8412b80c50bd211e212bd24516ba381c36441a3827a0ca20bcc13d034600440bc85df0cba354c12b8ed882f301a400a885b16aa340483f413d834600441af813d1e020c3c0bc8405049e4f5c02980190ce63fea202c021003e087c00a81af00d207dc038806d1ac613649c9430f8346087c00a81af00d20fbc17680c482f304f41af81a3003e087c00880690cde12547fd825723664a54029824f299207da09ec35f05ae348c42a8415080a068c10f8011002a06bc03483ef05da03143f78e6b07ae05e49c080190b3e04f40ce4179802a01a492c8ecb2796491400881af07de12546d7870b252a1e7c300860728060f3480340c5a4021664062830f26962b6c0bc8b2e861f0c3ca2b43358042025c61c41a387de00540d780110346151c0118421066a119c385848724b21c340fc821f00d2163c5e28adb165e4c2458a87a31499163e00a81af0346008c00884670a8e10841f783350e16121c92c8069248a087c2c78f010d93268478b8b328b1f00440d180150a8e1084233870b090e49647808e0688cf005400881a30a8e008c2108335035e087c3cf84672682084c15c848700a649641268249066e0d7c0e990e511c9119e0088197002a06bc9e787cd012e30148c4846b08ce180219ac011002a06bc19a8d8f012e02543e645478046470479b93410e1e0854841442180d200540d18011248a087c0d783ef24021084236848724b217ac9e587c910ce0c3e900830f0189108690092450e1e1c2c10a879f0b32031495f830f26962e0cabc8b46861f49147b486c926860c3c1ca8b0b1b9e2c1a187cac5167a2bfc9b8922b1ee1068e0088069248a087c00a81af07de023c33a820f17e61c343e682bd012a0c3c210848d03460d7c9ba4421802a004433a820f0e1a1f3415e805323210c3e008808f041e0c3c2ef8c7b1aa6014c084835704990c3e008808f041e1c343cf8675002a06bc86f8c190bd20bac23c89a11052275c4ea8e591a224bac8668b32843f004400a8ccd06ba0b9c10f830f14ca0f5c9c085eb095e121c6f8808e861f004400a879b032e005400882e70f36008c10f8ccd00d232c498f8db90bd5087e1ae8011199a336c35485e90d62014c6f8808f0bfa065e00a84cb061d05e69108178818b49140628bc7175e2ee44d18bcd188a065a062d245018a4dec4ea8d11249a4d2c56d8b2f02f34b5410f8b92818b488440489c3198a) (ReplayFast.packedGroup 6 0x3e9c19b8345067643c43f78aef164a074c1b58bef0cae12bc2f5447789a61eec69f89a6877f32740998e2f0bfe1d6c925870a875f134c4a74307a5ca0452182c60b0b8614ec72f86a10ca2193c54487ad079e1f64152941685ab050c00a8785005e00343b58305162e2c545858aff160a0024689873516062b048bd834315fa386c97291cb05a90c1600a802f0f0a1f8c42b8143001a32741828bad17064a142e2830717de363c972852b00322d7456d867f03520d4c823840c860f2f3413f9309165e0cf43f289b1198a3074414864306350c1600a802f001a1dac1828b49166e2cf4a3c8d12860b1dac3c2800d002a09fc0179453139235643f181430012100c0188dc126721cd456492e5022a45ec8e542d7934e27ca0a1c785005e00343b58143132a09e45f189b51392356414bc71d02bb2e9c87d8ad48287050c0ae423ba6124baa0b3d03d1669057600a8785005e00343c4801117022f245e58b45177a2eac58987a90c160e546618dab0c8e2cb4a10909e828700543c2802f001a09fc3c48c9d0ed6409c176814302ce215c5e48bcb168a2ef49438b130f5226d44e18b5b198a209c60488290c8e2cb41e385ff06a6057414b416782ce176c771855682cf00540b38b41177e2f043a9921f24ee0f3484f8b2882cf1ba400a951b0dd2005413f959902ce56420a1c789001a0bb481380150f0a00bc64e87870132050c374849904761a0490e8789001a0bb464e90270bfe04dc04782eb024a00543b582d716822f045878b29079a473216bc789001a0bb464e90270bfe04dc04782eb024a1ba400a8785005e09fc3b5959102ce2c5c1d789a1239908ee2ed91ed122e0bac98b41678f521ba40b389d51a2226d48904167904e302432385ff0aae04dc14a82eb011d050e13f876b10ae2f245e58b45177a4a1c58987a9136a2d6c4e182d7198a30244148b2d078e0d4c0b3402f82ca08ec017904124fa1e2496c802f26c21e6c00c81650f0a1e5c64e800d04760bb482083050b7a014c3b587c7011e04dc0708ced0afe409435486ab0dde050c1df830712c211dc8f28fc688ef0cdc23b8f92860f1c7418347c78f124b6401793610f3600643cb81652082072c02982eb0f8232fc1b182d723211e6e96c8f228f2f1e24006802f0d5f0bb4422410b85ca023a017c30502ca08ec006810b177a00bc58987210e3e2bdc5128b6e8217042c11d871d0e6e2bcc8a883ff97c60d2456a410b860a059411d8fa502160ffc5c8410b8ed61e1464e8147002a00340b2823b060a042c01e868904fe15343578bc91796289c5598b45177a00bc3d48b130f2e1e6c41389d713aa276443c8d111daa4efc13089e7185a23a44a187c70a7a4b0c25347c78fb21c84168479b9566289c00a8bcb0caa194c6e38c47138633146048a108f2f081450846af84fe0eb47bb89b319a2333c4d88cc51a2216cc2a6803d10f61c745a08bbf1556421c13089e715023fbc78943058f124b6464e93850cba0c142ff84d50d2f04dc047410b847605943c492d9193a042c5de8b7d0d2e27246ac8f77171a4e1432e83050bfe135409b897a8d2f005411d8785177e00340b28bbd04fe1dac40487530e6e27e2085c165001a1abc00a816507ea1dac3c28015001a09fc0b2928b0d2e1ea4085882913aa344438e87968217059400a823b0ed61e14006827f0d124a2c3d4869707a20f3c38e8a6f15661e5c4e18cc5104e1e6c1b7858302151e6e3c492d90f521e1400a8165001a09fc4138647089243a45c88305211d1e5e4da882e8d2f09fc35783f50e3a2cb41e686968d5f1c745a2427f84fe36445a346978e3a49ec5e546938e6e3f1a182c23b0f124b649b082eb0cba17fc01183250609163e4f6802702fb05f456f43058b4a16ac2ee849883070c14560401b8306006a11dc78925b2036c3c492d9001a327411d904126c20bb4047813701c2180c6778e4f24c90bb626a84591a1908ee3c492d905da023c22493cf09aa08ea176c78925b24d8464e813702ca180c3ad800d026e4b642ff86630cba191c1764385966e2c145c2901f070910265838b9516422ce41e68385872a49da176c019002a0bb48bf913905ce11b494392c525063ee4135c54d0b6623bc7bb41658f124b640068c9d0f0a059400f8021026e17fc9b08e850cba198c00882e724ca422c06188550d5e0efc0b841658f124b640b2808f089213549e78e85002208ee161894082cb08ec172816484771e2496c87870f8e2ac406d8010830709ac4a041658f124b6430185ff26c2393c3ad86470cba00641758d9f00222ac464e816501961e2496c9361001a00543c387850ed603ac37495250bca151493186c50e1621540c18b01247e4dac4d0840513ae23f472c92ea8307102458b400d801a1e5c149400d993a04e43c4800d25b21b22006c0150d26191c3b586970f2e00345d58bcb17023a2430587f5138627346628eb51cbe2dbc00a8bcb104e1ea45de917b1e9100363cb8697002a1e1417186930c8e32743b5879b001a060c93b87c923d227246ac823a83070054323876b03060ba493387f51056275468889751d12514451c41838272051c174876b0306066c1c289a5003234f48ae43858bea181c32380151e920e142c7876905924f4a0c1c38f0c8e00543b5838d04da1d7c7a4860327a6181c2c7400d993a0b8c34986470f0a)) (q (ReplayFast.packedGroup 6 0x5392205cfb7247e18943fe882124aa1f8c3448aa108163f6498984cf17a61f2e3128a788817189492a87e317a61f2c40f881908162bfca3c838f10ba33c4670840f03a6116c2308053049e37125e9c0e129c9102e40f881908162172550c5d3158929e6916947c85430aac66282a0949b1dac24f8b3301c62d1c6ad876f25462d0a51cc4950b451ab62f08ccd00a23404736848d0a3e1ab46f74a2b8fb21cd429e44ed9eee26cc68886130b3213b44ba4a259b22356c4034a118ca2434434d49fb8ca246024fcc01524a927d606882fc93cf19ac41e49c784a62d224bdc8d50411253e64e8e70929b26d44fa9416922f176473149138a021e623abc0670eae1e9c3d293ac830720040c143058b060c12477c5af138d17b601185ec91b32084753405b8c4a016a418c64b1bbd20be00a948a901f0054a0347c9862625323e3c01508f11f0e2e38d3a8f7f3ba47a4479791b2104232bce8b1e910c0618080688283471484f40e39cde01a2047c0e3011d04d609a808e825f04bc0474105820a023a075c141011d0326064808e8187030c04740c18182023a057c0af011d008601080ea828b00840a2410d8042043200fc01f0289042600f8108862b1c748d140ef81c21e143b580ef02161abc3cb83151dd630645a8431596a20d7c46b87ef0b5a2b3c7d98ed70a0e257418a8807138633145cb8657170a3a5c5be4315a95a0c5448946579f66272432b8e79153239da3cdc5e11dd51e5e070810b16a20d7c7358eea8e934d445c146afa77a038477546ab9612009c59d468581c22e8a32bc9cd1d6a1a6c5cb45c390aa4072295ce5118d912be7a287c316f111de4258f27107220f43df83e902a90efe177902d08a63d22182d26d2692164c6db80f715910bce3188e8485cf2b1c572833f163506163908b9a82871af43f386c081df038417080ef06ba07bc7a7410b81c203be8198b9a81c31e2400a800d005e005c070810b0d5e03ba085c0e1002e00bc006878902861abc173818506b6042c3f741858f12003400b80e10d5e0b9c0a180150f0a00bc42d87e9021717ac8bd810a81c3005c17080e083074dc40c28b4c81c30bcc0c180e1002a005c3c2802f001a09fc3c486af05ce0b9404794210c8e0efc1828bbd17962eac5c08b6f0c1640821dfc45327fd0ebe6228bae860b1c748a880f085e7060c00b82e5002e0b9c017800d002a1e2404784d5284236c43408f5a8307038400a8017005e00343c4876b028629540c18bcb168a2eac596921112d227546888e8917020bb49c84183802e00540c187350e6e2dcc35f8afa85ab00bc00a8baf002e00343c48785188a0bb48c64183802e00bc0068789193a1dac0c18b3d05aa344c59b82ed2802117c0a192dd08ee499216acb1906862b120c1c01703060b541a18017001a1e2439a82e505e6270c66289690c8e50843a442f3802e00bc00687890ed62b4474482e7011e45ec1768b6085ab1cd48958b1d04870b942298748830700543c2802f001a09fc3f289b3136234446628183164a2a1c52189fb143a421c51892a683071dac00a8785005e003413f87e51366344440386071362307466280170f1232741e68cbb18123fe48058d4d0636191c7bd803b03f211240c194010286117c80141838306285c5518b791b8e311a0c1cd1314162a5c75440e1802a005c3c2802f001a1e245e68bad17922d1c59780e11706171438e8bbf048632ec9108143908a1354a10849327a604de9ed894081c31e145e48017193a500422f8aa0802f060c0a180170f120034176909f204e00bc00a8c9d0dd211dc06d82f3026e0384a06857b23da0efc34241838f12005c813814301b61e24006801705da409c0a1802f193a0ebc047813701c250342bf857b08be17c4925914322fd005e0a180150f0a00bc006827f0ed60b5400b8bc9168a2eac5898b8115b20e5430580d7189640a45c8834506762bdc1b58b2c802f00543c2800d002e4a143b58785002a003401781430932005c063827f060a4dc459b8aff158a201c2e380d7139239e40c1856c881326d47448b04860b005401780170011060e175902e828f182c6e140c7a50a04440638009163104465a48b8515ba2bec58b83451a31031e00492c503064dc457f8e890b8e035c4e480419cf23e9c2b690152669005e3b58785001a00bc00a814309321e2423b827f193a051c97280410266087c2d684090bd6474c33994210c0a17fc636808f23961d6c303816903a6031c386819d03f20f1c00b8b83162a2cbc56d9351067633f200bc80713923e9c2578017170a2b7499a8b16802f201c4e68eb5138632944e58ed51392396418d83230076005c5608ac515920c1456540178676044400b8b02895f2c6457e8ac3163e0e5487844098f0a00540178143043e1e2400684770ed61264972804122f6472c2f084af08120e160fc8384881309fc5e69221261220ac72d92ea870b0e145a48c45170a2b7458b8c4b17290e1613f84090c164d1432583848813480440389c91cb210247df864b052a2ce456683cd06760c6a204c807139a3ad44e18cc513920e142048e0d1e8112be00a878502861e240068477005e1dac24c92e5008245ec8e59201193a04cc13f870d0f3e1d6c0ba86050c0e191c624882713ae275473c8d11100e52b224ccb3d16162eb45688b79136a0e5406b89c910fe) (ReplayFast.packedGroup 6 0x45cc345905b0af90e860c68dd7109e215402985df0236450467780cb0e8e0fcc21a846500de01c447583a11baa4cfc63984a51296191c8d48d6710ce4b941098405248a0924867889d071a059c299909313aa34448668b5c8a672f3443f8b1687e733bc2ef8def0b4e19943348f030fde16847c443f19e065434232857c831b177c6668d66823733dc08d83f10bd22124644411b949a0fc4a7989ff110e17a42f285df10921fac08d835106b628e4935941305ba1514931818d0a66050a1f8ca4d110e21244be83f107e619ac6c3801892fb29342ef85e50bd221244be45459b4615124ffc9ff149b00547728a4c9543550c560833f15f925f600a897d15da348c5a8497d802a088c4be82179e4a279c04c8095042e4994614917e92fb088c4be49e7a0223c92443c9e7110d29362f48c3293cf17a400a90a6910f279c4434a3999b63e7c77e49e79092279a512cacf01ae2dda4f3d13f13cd27fe42482311b5219aa4fcc8210011271e0b3939d004e384a4b6c0271601254e4e489d71ef21eca47ac7470af920e633588388a4714a429185fc907f199433480188dcb16e47be466f8ce619bc00c45639cb630fa25ec00902cd0f8e32a8dbc87c30f841f18018832319ac41f401f897a064400f44bda6ee06440a2440b8bae28e2129d0d1034d088619e8ff884031b942b141679676094c00a8bdf1692059c5f98b470402102c1108d5b100e273475a89c9097a2c641298ac5166e2cf419785c70bc24a6459c42219676088425e8b1911c201a2110c9c708162d1c12984bd16322b140b38b3704022a2c523882104422cf42e3832f0bc22ce49158bed0c963bb44ab89711b1a0ad407a844106310cbe70287e88443102c5a38253097a2c645628167166e08042f490b91a861d1419b8aff27120882129c32f097a094c47a8b1884a7094c5a48b3502ce2cdc100832f167216c44a98b3d0c96397c4b9896f1cf221e46628f071fd237b4223846d16862cfc385935d0f3e32545a3495392a612f458c832f10aa014c7d182d786ae085416b8d8e92a712f458c8cad166523d61b58fa291c3038484f804d0de514be0a082eb05c2014c09e44bd966612f42978d02897b059c59b8ac5097a2ce42da92c92456080419786fb1516291c57f80d7067628a44a48953183a0aac45b887d063e0ac4883811f220a4cd40dc8897044a4202297c4bd25922ce45998167166e0804428884b10aa2d1c2058b49167a2f3c4ab8d1117da289225ecb33065e12f4295c5e11a02123442a851f1ade014225ed00716660cbc68584b9097a2d1c9d88fa2897b0cbc5998d0b0972059c25e852b11262cea295c32f11c21c3c0fc870b0f3e2ccc25e835f11ae2d2468584b91002102c59e8b350a762b141898167166e080457f80d7067637a41c483c7071e14ac2e381d30a5e4cd420b88f5033e3ada470cb33065e12f468584b91002102c59a8ac502ce2cdc2498c6d03a607bc57f93351f4e2cec4e48a4d28a512f65998d0b065e3e8c25cce6b03620d7c02841f797da25c20cbcabd0e19059e59989f902ce08041978b4708160bb459e81f706be1fbc8988d451a0e16b45a48b351672065c29d91091b1e25bc3cf8cc5192907de19781f705da01447d183798bce117c25c84bd09162a82176c5e50fad07de2058b4702ce0cbc9d0835f0fde44c46a285ad0bca176c5a48b3500a607dc10a819685071e7c67f416782ce0d6c59941678fd60cbc6a28b3505062cf429d8167158a0b8458c820105da2b8c66685db1672094c5a491090c962ccc4b9896f10a221e46628b471f2e3d6464a42ed9a8a0de2141cd4505d90806100828310aa2cca392c449204a0c8e172808e85db17945fc428392da2cdc65e8201967a094c5a482ed0402183c14142ed8c220a0e5f98b46840308041418ae312da2cdc30386e90e5a2cfa141c2011f45073e84f844909aa073a100cb33104225b459b832f06be228c6a280530af22cec10082e11b4e085416c81f7213e0bb43514201865e0d7c6a280530af2323c2058b47166a20844518b3902ce2b1459e89ff1516291c58c92c9032e0184100879f0f462d0c20990450e15080629d864b192a275c4ea89d913b6396443c8d111daa3ad447085970b2611cc2aa828311163e2c43483d304020c8a141c77f05063d9a0cbcb1925922ce459e864b158a27fc5458a4715fe0cec3928c9513ae27544ed8e5910f2344475a82b10b2e39a40cb472590420cbc3cf870b0e1a11b40fc872498171e7c0f14bf9999a3e8a4b6c55912da1a249b88bf39676038c599496d967a25b45f985e9062e2cca5f9cb35167a25b45f985df199a3dca5f9cb3d12da15643038fa3199a336c3548fbb16760b045f5c4491089018e2b48063023d25b659e896d1672342c599496d97be2ccc42a8cad15fe2b1406b8b350b62160c58c80f715fe0cec59a832f1a462b8c4b6804b80963e6c6fc4bdfa1222cca5edc6531a3d1d562469324865f1d541974bd383a64cd228ec4bd09721474550c8891b2d1d565a092970eaa0d7c59947559a8a49c220ac4150eaa39ea53cd3d50de527e60718b3a80b7102c02d858993f24022205cb4704fe0054534405ba0ea2cca017c7fd104249547db923f0c4a102c59e9075005e207c40c805b29ca428423094df05e21aa473a405b8c4a3f642c491c30d6e016c2ff402f805e))) (q (q (ReplayFast.packedGroup 6 0x268c1d78e65170a485c4e489cb1cf221e44cc891d15ba37ac0bb86d70e961d34067875691a3122c2af83790a6f1e7c234cba316a211a44258d0502ce3244584853716ee312c567487f813202543268ddc90d7121c84f448b86f21e9424547a797461e9600a80691799122e2458ba08c5b554c83d448b8abe07141bc879f0e16122c5d18c1b05ba305a2afc62d14ba157a33cc5eb10cd157e1bc8b73096a0de45b9886b02f62e542db862d00a62b745d180690582157c0198b168c5b05ec1bc862d0cf2132442584228cf30d7c0bd8fe30c5b07141bc862d22620d7c3f78add191e16b42af8b1700c2345432dc2c11745157e1bc8bcd24f205ec5ca81c50f3e0fbc5d182c10e16363c386930f08da2cc40fc80f71ede0cec18f864711f634442af462d86f2132442587e9002a1f8c4e880151e71157e7b2880688cb3f9457d4197946a21aa0bdc1c5032e05ec232835f0a56359a232ce6b032e05ec1bc88d724b105ee3cf81c5032e360c1bc817b1bae341c425835f099105ee3cf81c5032e11943868d0b1b06160c1bc84af0abe235c5e38a7715762dcc4358bcd075e2e143d387a50a763acc4e68eb51cbe1a840bd865a8abf0d6c55e44658e1a214464784831bae2af20cbc1c506f21e7c0cb80690c5a2e8a0cbc1970fd61fbc2ef897c832f11940e2879f0abe065c43f8015038a1e7c4688c990cf23fea468c87f0abe07143cf8df506c1157e0e284998f3e3cdc422446590fe07143cf8f370e161c342328c730cf634a42af8213108a0d82232c1c50f3e3cdc3868d8308ca4cfc10784988b371ce455f44658bb621fc0e2879f1e6e360c386859b02360054733857d09fe190423290e10de608d424c487f86f22d7a2cdc1c50f3e166c316c8431836305c6c482dc8b370de41a04499a0e22d2a1ebcb7105ef1ce457c41c586f20bdc00a8b9b06f20bdc00a81c486f31e8c1bc8ba907ae4a6c70343d787ae1e8c1bc8ba9173a0a4c70388551a464de21ebc7a306f22ea41768e0686f320843d183d7178a1eac3d683ef0b3643141bc897112de34446628f7f1cd21f4440389b50c1e059c6178f7905d22caa1bcc7a307ae2f14410859b218a391434487ab0f5a4bfc1f7837926e652542e380d70aa227ec5c7862d06d62cac19d838909320e741cd877d185d18b697f879f0f460f5c5e288211c8a0de49b985c70b36431434494950aa22e3c79b80d71c0e2bd41a284991ad212e4542870d038e48ea24cc87f0c5a2e721bcc8210f46234457a805106f21cb483d43798f462bd434492ff06f21262468c8210b3643147228e070d121e8c1eb8bc5155e288c53587ab0f5a4bfc3cf83ef06be228c3f78d45171e16b49cf80531ffe192c8848f8b0c0e2e747348b4313921c2c595887918c5166e4108e451c0e1e8c97f879f0b36126457a8b9d05822f9438581ef086a119c636459b9c0e0d6c3f785ad0d121e8c1eb8bc50bc2179c5c79373292a15444b989711cf2344486d8fb51d11154632591090d361f4c54c89c91d11126639c939e87af01a41cbc7a317390d060348ba2862f179418b42f7a8462f020e2c7a11739031e2ef8def0b4e19a4a8640918812176c2f0805310020fbc5c28add24f24964598880713923e9c5af80c7156a2c5c0f78d15012242ac42290e122a5031e2f085db24b22e8c06a8015081200441eb85ad02f201a4987829302ce0fbc19a81c50de239544c08dfb0f32201c30084dd138627340929295198a329475a80db018e3e7c99591a90546132442483cd1ef224642208963072e0e6461741c58022035419a83d702f201a4987899f0bf9036e5928baf10d6302206ac015081216b4008817906d612640e280db1392272c4e189cd1cf224cc76a8999198a3ad42cd80d4838b17846b3811785c20bda06ac29302ce364401286fb0b0610f4a2c8341022e293c5038b7316c22b244fd87a30aca15b43ef855101aa1d44220908704aa071208bd4590a761a64350817b0e7228ec57d8abf15d21e8c32785650ada1f642a78117229e320c254459b8ede0d0657a873916d9036e2ed829302ce200406d82e125a1036e2ed82930bbe176c06d909f1ac623841a044998bbe160c10c8d788813176c2f085df018a502c5f9860b04331ce457740db8bb6177c01280db0f7a19bc224909e81b71c3479b870b0432166ca7c855e818b20043038537018a0a4c0b383af004a0dac9e683cd00a6036c29b829302ce009440093ab0ede258c24c88d10811036e29b829302ce4f341e680250fea181c972866f0bfe17f472884d3099e032400c91d301b6072c107906d240a092c3cf877b06be3c5a062c02500a60d7466d885b0af2224c3378beb01892fcea058bdf8e722ba25a1c3570fd6085442d8579039e1a8a411c7fb0f46208a53ac39b1e160be24a5c94b062129363258a748167037400580b28a3b117c2f3851c83ff00442f381ff1a862c6a0ffc01116ae00541898a4d13ae39649c782e715ca07fc3e482e302cd293600a8b5f05c63f7251cc0f708da27fe75f8e1692fb297442d494b98262112443c84f110e3474475c0e5113b15fc22c8844910f1bc42309444909f18e47878d1d03e23f5c4224849a1762b82318c0090c5b0a4c0b3453389263d220f3c1e700a61fbc3798361053246421f9c71f161d0e860f68248831b177c0c68dd707421a94316863118e6) (ReplayFast.packedGroup 6 0x499a287cba317720b543ab8bcd17962ebc3eb80e10f4a48a497b8623100e22944e48b951ab22b7428790fb23251f5e6cb92f68f4b1d5c07087a485ab2ee43ab8ba3075e4bd45b98d9705aa1e9c03883af17721d5c3038ba30afe13dc76d91f31a191f3e0ba864d0bf91e9e37887a593021e623abcbcb0f4a1d5c1d747a5887a2f345af8bcb175e145c4e4880717461f746c8921501c21e945c285c50aca334439b89b315f61f941748d1524cd1e963ab8bca8a2f10f428b875788be1d2e39a8b728a2f356473c8baf170a484c2e287350ada351c38e8b7301961cdc5e08afb0a2e2fc493344b5900e2e8c90a80e10de1125e07086f28853039468e4383a90a206214dc4cf0f1618a41c1420d8c3608320f9c4b5169107a614d816b00e502d6379804d213e07a400a81cb018602d42a541e98bb607cc6cb86f327aa134c026849702ce133c00a84290e9a2d7c0138b0103e207a43a5474d83ca07b43a5c0730d2e5032214c6f327aa134c02680150d0219341bd87630f9e1fac38792dd046a0d820f9cd9700a6059c37993d5099e134c026801510b61f9c312943129be430440f8681213e072c214806d0ec607cc3cf89f303f22d7c20289a10ffa37a458d46cd8cb6042c366451fa122147a366c0111732004465b451f8216120c0c2835b1cd61fbc2d6865b002229644ae82e11f6635440bb91451c6e21e44eb82e326d50efe19f8f1c830b3b5c149827e821705dc0c281b102160fbc1df835b1cd6147c3668d9305c23ecc283895d1742480485189d713aa21e46888eb326b62caa366c65b077d147e1df865b0021042e1df865b0216132637986f103e23d821dfc1b109920efc0b344c9801211a484541b183623b34251c17712da059a0d8c1850946196c0d844a39a5a1b346a141b185c60b9c0c280111dae05dc4d08ae516362d5c84d90b2830b13242518aed21da01440d88184894705dc25184c90a3e1d2c8768b9716ee2e1c5ce87f305d2266a3a5d0a10f0a26fc3788f330ecd18c64eb8e790b5e34bc7ed451f8946059c87680088993128c180863089470b8c251929f00d1090e12186f48947211424182e109460b8c16780510a3e13240bb451f8bc2121428f44c993423ecc9b18264859f42843c293d50de2447422e845301320dec1c24177a502070c0bb8bfb19b105de94084c903861d3437981d30de2114c22e81770e962bec5e683af0eae2c5c4df8add068a0b3c0b3829307091d5e26492810e9a090c378474da5021a140e1474b838a1a1e3c28d968cb70b849c188448abf4d740e142a593462e145ca8b73175e070c2af8bcd075e0a947828bed12e2397c7d9862d8526038495142a5854a36422afc0e3174514de0b3827f072a0e2225aceab162d0fc62ed91730b4e06641f8417782ee1322256c6db16e609b489187bd1489122e42a8b5e88d3215400443858ec61d9c29384d68683026404a8686854b0a4c76b41c3868202440e184b5043f3c045af41c381222dcc0bbd09116bd02465e38bcd0ede05ec58b8177139a3ad44e589991daa272473c811107de2ebc1c28b730e3e14ec39c8bc10fb22bec10f85ad08d22e141d78fe71cbe070c1b580911065070e5d78abb145e29dc5ca92131f660a4c0e18167054a0a9c4a64469870a04440bb89cb1daa2f1c5e6876f16e6496439c8afb175e1c7c5e0821f0a761f64166930f02f62c5c4e48e5911462e8c56e80531c562cc43ff833b063e07e438789a720060924351926310ee07b43408dfb27fa34321c2c38515f611a40e2865a88d30e1457d817b162e05dc4e48e79075e4da42138e6a870b05ec58b8177139239e43968bb9038a0ebc5af93690e4212e45e0417b82f62bec83e817b15f629c41c285e7061a0d040e2438582f62bec94e8ba315ba05dc4e48e59052605e45ca8385066e0d6c1a889a1189a2cc21c2cb8515ba05e45ca85b513461e94034817b00a205dc4e488791cf242e4909843d0de226043cc84fd0e9a12dc598846d1bc905ee32d86bf06ba196c6668ba300d205dc4e4838505c6059c0bd87a51cf211a48e89212870b17942f485df1f7505ee5e68e6b01220dac90c417782ee2e140bd85e50fae2d7a0bdc177170a0d040bd81c5070a1324234c35d0fd64864233885a870b05dc5c2834102f607145e38bcd0ede0fbc94988070c0e2e8c90c930f106a36742bf41c59922351442d835f00a214720bdcbb917460b04aa94177974605dc5d78bc722ea1e920bbc7a7100215645d1829316be4a6c949411186f2044408d8b5f02f60de4088811b02ee0c4c0e2879f05da215494d908b24b21c2c691870d20ca279c04c926282ef044408d83791662231c0bb419790aa1faa0bbc11106f2046c5af411182f60de470c837902ee2d7c0bb83790f3e07142af848b100204440a09279032e05ec1f7835f1a8a0ebc7328b85242e272473c8ba31bd60a4c16080cb0e1a145c1c241778abe1e7c00a848b06f211a2088c48b0abe05dc088819682ef20040e283790f3e1dac93c876f248a2d6438586f1109612ac3f4411186f207140bd855f091605dc0888bc71bfe2d62088c8010f3e1d2c4d1862d075e2e1490b8a9d087a14dc149874d0222350c256870a8e9b21ac7c2474b9002179c197862d802a11a20bbc48b1002157c0bd837907de234400a8bc7166205dc9de862c82ef00545178a77181a)) (q (ReplayFast.packedGroup 6 0x34444da876b17322e7c10f864884571cd45b2421f802a06de1a48ace8123024468889b501de30520cbc287235e08aa07ec05d01df005406ec091015e076c5dc4091815e04a440080dd01fa00540db80110bca024400a801115ba0e5407786f30de2065c0e98b3106760be20dbc0fd002a02bc06e86e7081204a4688880105ea0d9c0db85e50bce014c56e821f16620cec63c81d3092e4a4a10fc01502ee010c5a141b782ee087c1d740fd9a223aac50980fd1646296c1ca87f9015e03745d1811b172e1f8c35881291002141c308860f0bb627445c38acf067618f45a8884b1a462bb4612872718de2e6c5ce90f308ee049653282dc81fb02bc5d18d110ff20e54400811b136a202c3b58507032e1bc206ec1291a221fbc19b80fd136902be05780dd05da02bc06e85e5025234444da877b0ed62d54498864882330bd455090bf15c1044e19d8c5f12d1037668893291a221fe41ca880b136a13bc3b580af0ab21ac409480dd142e2e9473481b681bb037468887f9072a2004410880b0c0e26d43b580af02520d9c08c81c5000a17bc77581130afe118422c8125096a1bcc6d88681123d04960578d110ff20e5440088211016181c0e2825f1dd604a44da876b022615fc48492e3123204948f1425f872a34443fc880b0c0e26d43b580af02520e54089857f032f116484f41199a221fe41ca88211016184405786b112122ec450d95351eea39a469a80051172236c08c91710e3e3bca08cc39506ce2c9c99b8919079a275c05b94171cb2385c101820504bd037668887f9072a2004410880b0c0e26d43b580af05ea037408c8b99249a4ee484f8b27079a00142f7849d0ac62e2a08cc801104202bc0e28053015e0e540948d11100220844da876b0de6074c17c83371a0e1fbc17f802b038a1fe4405861106ce181c27785590d6224247ba8e691a6a21c446d88a701660d1419d8119032e2e749718b4315e9065e3788459200616b4230819716462b8414a8b1d096a14ec925869f0e16463c4b74197842a238457640dd9a2226d43b58129072a2e9437986f103a6116456882f90676427c59240af825234441ca82f5032e02bc0ed9095174a26d43b586f303a6316417f40af832e01744108d1116f24ca468887f9072a202c30389b50ed63dfc3078a0b00221ac409482f506ce2dec37886f303a60be417f92a11cd24ee49ea92c510e24a3c0f288a7028202bc06e833b163d065e3e3805d00220bd442a819703b62dec8488d23195a342c10b41db9a224ca20cbc7c700ba00440948197072a0cdc1af835518f20bec0ed81d301ae2b4c37a90910ead1f1e4108d1110020bd41b39049265204a4688839506ce2d544da8f750ed62d6437886f303a64f5417c928f066e42e23abcc6d00463d8a0edc39505f631e417a8a2d2072076a02ec1291a220e545bb8b510eae21545678ab500ba2c8c8ab8aec8eaf20042838eaa8103020409546b19a221d5c54381291a2226d43b5877b154e1ac432447578ff20e544da880b1eea2a7c3b58607155e1b8e9dc909e8d630cec53d41138196044a324cc5318f108ae371822a87eb005452d42df90a63f2a067c3f51772494c021c01516be0fd400a817700860d7c6a29258808700543588b3102ee0fd45dc8607145e29dc5c2801105261bec5a487c70b5a2b7416f80e3179a06143bd8043175e1cac4038b731392178473c8879172a268c9098deb135a03dc6e78443019e19242ca90ad1251010e5c281771832177c94d8043172a4c0458b475588a228cc2be46b18eaa00540bb835700221f1c10a81410fd61ac484f8f8d0e1d1d561fa801502ee2ee48b8925687eb00540f98bc10eaa0fd400881c3204e03847d443f5802a0fd23aac0150d2305dc34841f3802a2d7c00a875703e61f5c3aa81770d7e119c44982a48faf1f5ca634755802a07cc16a4311802a0c420f9c1f30c0e005496c861f0c3607c45e68b850de61dac070922903862f2c40389c91ab21f947bb87350b5a2e543aa8b728eaf005456e8b170eae1ffc312902705aa071475181768fff005458b8add0eae07cc3038b8501ae1f7461a87d713011f7600a8bcd05aa0a4c29b475783e6181c00a92d90c3e186c5e6875717963c040bb4757802a2e1406b85cd230e10346d989b3072a1f746888b491d66201c1778bc70ed620ba2b8ca0100310c463b580e12452201a0f9c01503e603843ab41f3802a0c4458b85710c0e1bcc0f68c35204e2f340f987ff179507ce00a8b850de6074c58b829302ce0e540f989c91f4e43c456e47578eae070c5e54757802a0c443ab8b168ae305dc57d834717950c4619b80150ae20c440f7817715f621ac5e5431195720c422b8c337002a203c5e581770fd633343588571004a345469281c301d2216a435c34b15b9203e00a82e11c711ffe00a87568faf30d400a8625170a187c5d78d250cda05dc57d8b1717960d1c2e287e51366334400a8baf179618945c285c50c0e10f47d6856c8f4b4aa482886028eaf0d2456e451789aa4c7c40742d597961ca45dc82d525ee32ac97b8bb9179a0b543b58b5f17962e141d7851713921cdc3788afb08a634547a481f28a2f2ebc6ac85170f49143e6688d110cb21f74a9644b58e9a1bca16acbb917962ebc3ab82d50a1e2e143a58bcd17961e944d98d1109691e966a3871d0e6e2f0457d8be50282) (q (ReplayFast.packedGroup 6 0xd7c0518ab300ea01dc02b807900aa01640578a811cd61c7c54940af981a05dc53f80a315660bcc55b87f5080e2a6c0578a83199a16b415e8aa307d60b8454383cd05c62a2a15ec0a3156605dc53f80af15063334203807900ee01d402c805500ae17a42f28fbb078102be0bb8a7f01462acc2048a8706ae219c10a87eb015e21542f480531c560af48cf40af81462acc0bb8a7f08122a1c4338c0d05e62adc41082ff12e202bc23c4409880e2a6c1798ab7181a20840bb8a7f01462acc04f80a1151e0d7c20482ed0fde29ec2d682ff01ee0cec81589728813101c54d82f3156e30340518ab3152e2a7c1498a8b072a0f3450a8a7a880f028c55984071546342c5474407981a0bcc55b882102ee29fc0518ab30d122a3c1af836b1a0e2a1c54b840705fe17844b9897114f62a4c7d38d111d121dac3958aa71a2a1bcc5e98a82880f028c559817714fe35bc54742f381462acc1798c8f151d0fae05080a5087e101c6c642bd857a363a1e0cfd50e562a4a179c17714fe028c559835f151d028e02b805900ea01dc03c805507820fac0bb8a7f014634545418409013e02846cb8a9714f617346e080d71ae9028e20480a3014a1dac38e8aab0e6a2a4c25a87e5137226ec76a8d710fb21e7c6c182f3153512d639a8a9314f616b42e68e63152d12b62ec845f14d912760158cf48917213c44e43c18e523f52121c1ef04850bce53d83c1150e102404f80a105e511e61748a8a887f192c60644278ff620aa204c42705c21022213ca83067a0f045434409950e0d0c53d43eb8e6a2a4a1e0c17714fe1cd438e8a9302822aaa1d7c2dd213d05de03a807700ae01e402a805902ee1c8454042dd88a215da167c493018d05de02b805900ea01dc03c8055059e37f41118177122a0b74085417782ee117c6cb89811f9a1cdc3748ab286eb210c08542ff8b5a2a8c55d934728b2192c2048a9a85e703dc090417782ee088c39c865b15250b764108c0c82ef01e403b807500b2015402b82cf02ee1bcc0708a9e82ef01e403b807500b2015402b8177059f1cb47ea41779506088c4df81770397072c81641778dde0b3c55b8223153e00540bb8c271e92009c54542cf8e5a2a9c66c8a8f10a22452152d0a1054a19b43c286f127aa0b3c279928f1e1e5112152cf55286109366149482845b194c5c341c3a29e0b420bbc691038602045e581771da6490a0bbc177038602045e587290de62ee20bbc0cf038605dc5a4822d162e00ac4d98691277220040408bcb27aa133c16a824d00e61a5c2ff865d172a2b74143c34919b909360408bcb03da490a116c1c3019e4ee4422417782ee070e0708197977205ee040925282ef200404082d51e9213549dc92f925b105960708d9682b3409c3e7415585b201ca0a7c0731dea3572040c08109161fac2138176822b1bc4379846103ca07b41798072816702040598bb9022a05940e1411582ee020430d86f3017707940f68e8481670204a92861b0bca05dc36d82c11aae4d849ec8175095a0552040c08108f205da040cb5f0102179c92c80bb016602040e181770bce176c34286f10de611641199002817702cc04081c302ee0d7c6478bcd0bce014c56e85591a1e176c6d2824f049a2cc40e981f901ee02ec58b833b063e23ec094802b05fa2d245d180cb008615fc41a8da0817702042f3817703de4962040cb5f02ee02ec1f583af030a2f3456e85e113462e142d68baf01022ee408a8b17028e39e44e491b8822b05dc1f583af030a2f344d18b95170a070c3bd8807139239e443c8565087a217c0a080e925ca26b408a8fb30a2e4b72040c17701760fac5e680810d7e2c5a05dc0bb16e605dc44c8081179a0f042af40bb962e2e8c0bb804300220a4c0bd92e5108a13540ba85ec8167217c2f39218810302045988801075e2e1456e80d706761f745d1408190020204059836b10bd02ce8ab82a510b5020640085e70bc22e141d78b9515ba312c419402d959e10345bb402b8102156468887f9072a076c40589b509de39a4358812905ea02cc015802d0176088c1a38009100a35aa05dc0b3005634444da877b0ff20e544058e691eea24240a740b386ce0bd44008d11012226d43b5877b0ff20e544058607010215642778e691eea1ac44848129144e2e7c9248bb527721bcc0e982f905fe0564438888f114e238c059833b213e2cb2040cd110d6202440cb8a2703b62e0462388db11721fe432c8bcb072a202c4da89090252001c05d82ff0aba03440408947050e0dca0cbcd1103b626d43bd87f91cd20e547ba880b121200ac1ba8b85000e053e05d814f263208b40dd908911bd02ee0168d11136a1dec3fc8395101613bc7348f750d622424438888f032e22fc46788e3128e077c11680bb05b90dd6015802d1a2226d43bd87f9072a202c2778e691eea1ac448481290cb2311c44788b911b6233c116808105f60d1c0ef800b05bb06ec9af40819a221fe432c8395101626d4484855d01a2251c095817f010100ae68887f9072a076c400880b0c0e26d4277876b1cd23dd4358890902520bd41b382f905fe0d24015815910e2223c45f88a711c602cc2ae80d1128e0204143929317461b8c9334287879e0f4421f83748103505c4838081087d08b63fc839506e64c64156822c84bf29bc5138c02843f20ec1f3883883b7076c00a80910252) (ReplayFast.packedGroup 6 0x338480047319abe059a393cc190d991ba6254837c84bf10fc1be405580aa097a318c0551f9d00e601c86308dcf00e402a89fc8dc700e402a8952863300e402a8318803b00e400e41a18072068235fc03900aa3722358c055188d0ace02a82b28d2300e4700468d80aa30aa30cc0550c310dbe02a803906dd00de01c80368d0b00e402a87b0824f015401c81268d03015462b466d80aa34d2324c0550d1918f601c80551f1516fe01c90b68b6b00e482145a180aa41322b2c0392159157e01c80551fe9157602a8039212d152601c80551ff9148602a80391fdd145e02a88a089df00e454444e580723e72261c03910dd12d601c8864896700e443444a98072218a23cc03900aa2ffa23ac03900aa225a21fc0550072371a204c03900aa21b2203c03900aa2232043c03900aa021a1fac05510e1017e02a805e87d7015444543c180aa30b21bec0551ba50d2e01c8fda865f00e443042f380aa00e43d941ff83fe0b6e5a98a4d169d0afe1608d66857b0d6c00441838306201a15bd333178108ee3fe936a825f123477e40b7a2a64cfa054c73715d9007e00f85a681230adc16d407b86e20ddc0a680b6807f3fdc7bb8e80807b1fd45ea403b8fea0afa01cc03914de00ec01e8a43068628da01ec03b05e600e453780a914ce28dc1a58141147500ee01d80a914ce0bcc03d8a571dfe191c15e8a63091a00e4537803d14e600fc4d88cc514b600543378a770fea209c3cf90a9012101ee0978a5f007e26c4155807a825f0bcc01d85e3007229bc097872914c504be1798e63007500fe179803914de00ec0548a670e521f9401f8a6281ab06a4760812f02e100f601e803b01aa365c17940d581aa297c01e8a4b00761e14535823b108e29dc1798e63057a16b41e08c8b1bd90bce01c82f314dd0af601d891714ad08ee01e803b23be296a06aca4b00760df452d40918e6228ea01ec03d14c500fe22f823a807b00e43948a6e8077024451d8a530152299c01e89b1183a0aac01d836b007d00f6529803914de28dc2e691870fca28fc1a1803c8077290c01d8ce4807b0b84521403b87ea29dc01c8a6f007a00ec70b833d148e0b8c51f40918072130a01fc03914de295c2d98d9a807300fc52f80390556024452b807b857a0f0201fc4070122295c01c82ab14a6366c2da8a3680730354527809114ae00e401d88af149600fc60c8d930bd20bb451d8a3f0e8a294c51b954301ae16d408f403f87ea297c52580d5149e29dc01f8a3f06b6340c6a283eb14a500fe0488a5714be29dc3258a4b007e0cbc52985af1fd2257c77c807b191e32bc19b8ce480f7015452989490122295c2a685af2a5a29dc325896f138601ec4ef803f14e606143058cb31bb2051c884880b0d3613942a443eb8122295c325803f0b5e3fa443c89d7149625bc4288a730c16376464a87d322110cbe0488a5714be29dc32580d5149e00f401f8c910bce21441978a3700b2290a1e0c03b007e165c32583ea81ab024452b83c10b6e03521e0ca3707ea29dc0488a570782192c06aca5f01aa101e1768a4a8783024452b803b007e165c4ad8935081228fc1e08a5f0e56101c53143c181aa179466683c0881300fc0488a5701aa00f47b78a430812297c2f288670781102601f809114ae0fd453b803b0b2e21e44eb895b126a02a453380390a7637b4254872b0e7229ac21e8a6314761bc41748d8f01c2302a06aca37093e024406a83370fde1fac2f58855149503560488a5714a616c424f8a4b14a6024452b80d5147e0d6c94d8fe287831ce451d40d58a9a00e401d80d7023e22bc1558d6c8123024453180a914ce05e43958a4e812302440548a6706d628ec0bc90228123296c06a80a914ce02441ae84f8812302a45338179019a29cc06a8337147e339447d809102ce0a4c7a482ef0782093206ac03d007639ac3f78d07149e16b42ef8a5f14b600541498a77148e102451f80d51486385c47f8935080d03566838a5b05261fbc2ef88e101aa01a453944098152299c6838a5b052600543f785df14be28dc52985ad01ae1024521836b11c228ec034834514e6182c29b4409807a00e401d833b1bf1101e01c803f0e7214ec51d91d109510bce39a8a4e815302a417943eb87ea29da054c0a90e4228ea054c0a914ae1bec1e0801114b50f062ed8d6f149502a60548a5a85ff36140f68f0e815302a4179c71d14dd02a637d80110152179430d87150e3e298c87a8a4e8153005453b8a5f0c960bcc4ad8879131e275c01e803f0f5202a438342f3802a29dc52f864b007600fc2cb82bd8b7628da11dc5ad0476295c2e08a36847712346c184b30a4216820bbca69174102be7df8b0a814b059c05089d713aa3964048823a81471c2ca5c816d147902866048295104d027e5928bad174a0f343bd8cfe80f32d4414988e480ef1bd421a8c6c80eb44c452e40598b763dba02bc6131f8900a602a80291802013a02ac05700aa016403a807700f2028c55980af15022a7c00882f3013e2a4c82082bc813f2a7c0518ab3015e00441799525087a2ac406585e514f605dc54d807500ee015c03c805500b22a0404f80a1014a11d42df84a9126e22dc498812285e702bc1798ab7181a29ec0bb8a9b00ea01dc02b807900aa01645408aa3087e16ec9a3896f198a4cba0bbc177151d0af638a8fd482ef05dc53f80a31566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c42a8fb3170e214406e850716ee2e5c5d08ed716ca07dc72f405d82ce012c5a8885110aa03742838b77172e2e844258ed701022c24755805d1392270c4ab89d51cf204c45c38fb312ba16bc5148bcf187e0ad443d83e31fce0aca098cb0902ce2d440ce8d6f02621e6a0cec04b16a2212c2e1413180962d444288ba110aa03742838eab13923e9c5bb836b159e2ad459140dd80962d44428884b10aa07145b280dd04ae3ce2086c46d106103760258b5110aa2e5c428884b038a123c2ed8eeb01022e1c7d987e700a62b3c584863b0af203740b382e9021a2c8c4cd8b9d0d460cec6f681f9061d03760258b511096020442a8b9710a22e8476b80dd13aa209c61f879f1b1e2c8a086c04b16a221545cb88511096071424785db1dd618ec3f380530af22c2433e8b87159e02041748f491646043422c833b0de23274185873f08da12441a78019078e04c40d4819c8c77012c5a8885110aa212c0e28f4c891f012c5a8885510a2212c0e28b651ade3ce2211cccd03de00cc25886f487bb2bb408590d286ff014c019404b80962d42116c22d087d046608c8e028097012c3d24119824a43ca025c04b02362e5c6918aed192234045bb8acf170e34146ff8b09164604641bf890f0e42191c5cd8d87107a31c41f4917e86ff2ddc08d8b971742141c6698f0d072a191c1bf81668097012c5cd8d232065012e3f1804a80b3123c9d2404b973e348c3f587e91a0632b419b85ad16122c8c567804b172e00240b383dd00b232446808b770a0e2e1c7d98f0c80b33b5c69180811a0632b43f583370fd216b40258b97159e2c8c58484231bae2e1c7d9899b1e4a07e402c831f08da396438589d71c49108e6918d03195a1fac19b87e90b5a012c2118411866a3d22025cb0916462b3c576909105da342c5b28a251336012a1eecb9f05c6430c4e28411161202042818797078e0f6459183dd173a258c4eb8e590c761e965b287391a462bb231dcb9f159e08e46808b8687bb10444e285030f2e0f6c1ee801907b2404c8a38b990c762bb4177871b043a2e6c3dd870c8ed340c45cd473f88763d2237bc099012a1932361c8410de51ad619f8f1d1cb6260a2d2cce1241d129652e8080860b169418285b7159108f611e84a48d1725a47de900a8c733bdc1078213211a00647188c728beb24e41be45a58b760c1224dc11b1f32210c24d8bfd201d0bfe31c82fe895b22b425682ff9a3a0bfa2b9c0711481023e047857a8adf1eec3b445178132025493244db827a45c402944cb8766282224dc64d00321b0c41e43c589263fca1d0c79f1b1d0bc62d288170d15086610c8b66857f0a641d0428d841e1cfa12bc1ef199a0d745f285731295092617886f6848f0664481420d81d61e92105c79f0ec6081e088880483eb1e7c6c792fe83c3078416c8246836b2b542e08b8c835f2b4c2e08b8a82b7056c28b408d8e2e136a022c2e3041604fc04688010c4a01a42ff82e90089023610581cd1e92008c265813f012a00540fa808d0c8e0ba40d781b513aa344410387a50aed081e9148607049106d600a8081245206d49be41af9e92008c105813f012a023400a81f504ae0ba432380812452073426580970bce2d740d781750c0e15bc407843b1386126c66281b581ce47c410e8206835f082c7a480970bea23dc1e2408d812a04fc10581f504ae00540409229039a08342658f49004617fc04686070c4e0ba40868b5d1ad2203c4e181af0bce06d40ce83c719fe379c77341af802a48a440789c3198a0b6c00a808126fa06bc77e42578cde02348b941f584160734265813f012a07d433785ff011a181c17480950cde005491485a30b5a2d6c70489b31a2209264078b5c84173d2435a84d502ea409c13392f9053e278a0fac2e9002a083426581cd1e9205cc16d8b5d16b6496c91481f516be496c91491f126fa2d643cf8b011ea22f743f289b31a222d4c50182f283eb275c4ea8d591a221f9440785ad17ba181c16e41cd9e92008c265820d027e00541ee82e3102a20bc17485ff281a181404686070c4a188c25f93dd04a20a344d7820b033e062c12b85ab0b5a20cc15f82490f66091c0e6870b0f3e09dc3e981f4857f179c15f48338b5a067c19b824906be179c6b34249a452092440789c9139a356475a87e517561f4c34d4249979248845c98bad0fca342466f420b87ba0b8c265813f105e17fc31193dd135e50341468815002a189491483a30c0e3d2401182e9033a387c20b80ed066e095c9cd85ad0bb21f9c0298365049207e44198bc904162cba419c80f139239646ac831f0fca2cb2417c81505c63d24011813f105e1e941e2c57f078a01b4519482f802a3d240c783dd027e0b8c265820d0c4a409c313862307464f741468e1f082e20bc3f38856905f063c20b882f06be1d546b3482f802a215a40ac3dd1e9204fc26a81751db6409c409c26727b9203e6b4880683eb2f2c5e18fc30ff607d441348058f462f0a265cf49099600343ffcc272772099c81344cb88b204fc1718981281a0f160118095204e09cc0ba857f13c6132c87f816b223e0f123eec4591e911f5e99c8cf085370d9c3eb8db51026205487f829b0de21e9422b80ea8faf0bbc5a24779869620aa3bbc80713d21de43bb837c8fa7378c9b747c791a611d23d9cfb915ee540459647b1838a042a3abc6371e1e) (ReplayFast.packedGroup 6 0x216c68044338866000a032c06504e3082c001829309b60f5c13886cd250909c61eb8c1916b9019610580030526004426d8bcd17260f5c5c18065175a50542838b2f15b603dc1384507852610cc36689c689d30ad423c44338a5e00420fec7ad03fa37a21ebcb7100ca4f2217bc96b1dfe1a9c736420b80ca2edc1058af916ba0d7c6a2932284e32cbc26d8bcd02ce09fc9848c3f1062275c2368e5913fd04f6170813c847b158c805420b80ca41820a1c53d00be2512032cb5d0006050c0328b7109b6082c029823d177e09c417b836186aa0bb47a99027168509c610582ed09b608f45df8adb00ca014c0a1922117262f3459780f704e2095c1af8579162a044c5a382b9839a3d2441a89ea84e32cbc11e8bbf04160bb456d8bad02862e4c26d8bcd15f20cfc13882e305ca4c245068efc84e3136c0a180651e4a41943ee9284847b0194acc420b82862e4c0328b71170600442d8820b1e02215494d8af90fd632b458a8f2515b60cdc59781f901ee26aa105c0110526136c0c28b83179a050c5c98065175a082c58a8f9f047a4c24477846d1dfa34540748456847b13a4105c0650286136c1498167179a10cc013414396ba01940a18fa1047a0dac26d8bcd00060a4c984805323a606145c187e31a4606a41af8f530af209c415c89d71052081c070820a85732b6c5978b1506763e9c72c93511b5a0c6a11ec06507ad079e0088002828701945b885db028635bc17b41438bb6136c2a5856f05d615bc0328d070bb608f46398109012e062c283854502863bd40f38ccd09f108f66eb8d0700a61a943328669047a006415c82e523220d822b7cdd70bb615bc3528e6721de030a2b7cc730bb6141c743905e8a0f4874032c4db00ca178428f8b5c80cb136c9de81850ade2cbc5c98bcd15b603dc5ae9091175a01944ab887919a2275c6c6930905c60a4c28394ac8adf4ef4322835709b615bc2e181b08c8b136c2b78f190b870d540a08d45021515be26d8b5d0a3e179c7d0451fa12235bc3d844c18982106a23bcbc917862ef436787a11d310dce21b86f0815f038453c40a390020b6c02683730146136c7d98477015e0d6c3f78457021617aa22bc025261e0a4c68a8be521c2211422b8645272511de1b984db1f660a4c0b380a3004a0134400930f0102170c16d8647005627544c1829506aa11dc10a867f2a7d11de26d808106e63ecc149802702cd028e051851e87f335041be437386e6136c7d9808101460b8c42284592802260472b8d0c81470134051437380060b6c1b9835f009a0b046a280531ea6409c0888015010202bc1f788010c8e507ca06845908c24ed403980a505d61a5a1b9c01501020134004816706e6028c1bdc2ef1e510dce3cb80150012059c040921f0e363cb490340a38f66481a026c2db0c8e11dc7d9808106e6028c07084970cae01349ea8167099e21143a6800886e7191c16d84771f660a4c0b3802501021f8c2b780af005627541b980170de61bc49ea928f02160504972829506f6082c604437385b6191c23b80811f660a4c0b3856f015e00ac4ea80250fc6200490383f92652270c652909f052a30241b9879f0e7e1c321b9c64705b611dc7d980810526059c1ca83cd06e515be32382db08ee3ecc4008283908a0a4c1fc8cf30892038465386f08147481c2b7816710423ecc40086470ef6028c42282e109aa112414a86070c460f341418a3c8147481c16d88211f6615bc3e5877b02ce2004057802b072a26d44ea89c3194a1f9c1af8d4502620a541e68c0906e61e7c31180a28fcf27e40b3456f90423ecc3238293288e099c2b787cb8e2a487a2b7cf4909aa15bc4a093e88f671c5490f88211f66039c396879687f30fe422447a59ac646aa258c8dd08f100ce0f78ccd00661bd4258837e8f372e9c2d78b8c8f2f2bbc2d78aea8987130c4bd437390423ecc323909d06e51cfe3818d630e46082a1b9c7f906e502d607080b48c771ce457545c397522e3c2d7c64b0a3f020426dc01500050a3e8a3828f064d12467ef8fb71691123e77f848d0ce623c21eec3b301be207a1c2d36f0e524fb2147d25f05be451c3c290a10de2118422c8ce10f960e1436e828f1e1d0d3e39481ae83ef3b24326404b8f5611e2001c04b1be62d449d881f70006141c7808b5085670ba4591423da28208f473341f780962e645a8835f0e5607da098c2eb09b5000e0018b77026232441598b64826304c45248ba08263000c5bb8131172e0bb45a8413180062ddc09889cd1d6a2b3c3448b5106be212c0fb8d071f6640ea0fbc7e313a21fba001cacf03ee2c240018ba109062d42001c07503ee2c241598b65199a17845c385e9172e000c0258b9901023ecc187c77b115225d2159c04b1d8907de0258b99184207dc5d093b116a107de0fb8a29170e39ac1af8b5083ef39e44e4813180962e643bd8975010244c45a8405d92e21542025cb5100ba04c41718b091ade16b4025885110aa03742838b77172e2e844258ed70102284c5678a2505d22c8c19d8389073a0e6c02089731392275c4fd826108820df421f819d87a64212098c04b16a2037442583dc80b310e402c405d80962d4402e8131033a06a61ad8e6b10a207bc02982e1049e261c16c8be51a2a03a4489419d96a201741ad81311cd63d32098c04b16a2037442581310486147a098c04b16a2)) (q (ReplayFast.packedGroup 6 0x459a187ca1316ee184c1e042018c2a184c0948cd10ad20bf417d8201037a0e6c84483ea858b000c5cf8b7702520ca40018b9f16ee173406b8cd10ace185450986131a220d2409482c51cd20fac4668569061e003c221873703bd0c3e06b85cd19a2159c30a86131a220d2409482c51cd20fac49188cd0b9a035c1a4812919a2159c16286130ad2251c10081bd061e1132194c3491cc10c3e39d81de858b200c17d424b80061cd45cf4177936600ac58440e985c607bc68a82e10dea140442292c708a611648a98437086a55bc0299155293a092c30183dd0e1607e40bb90e10f3e1ee40748ba316462e7c5678b3b079a0d0c6f4429393763ad44d88cc5142107c60f68d84830b183c16240fd894a200400b8b4d16ae037441093f5038a563a06ec11b010203f42f280dd27ea219c0c240dd81ba046c04080fd030a4fd206ec0fd0bca0bd49fa81f1080a2d643b780dd204a05b406588fc842f0b0400141f18d5e04520c2c02702ce03740b6c7dd2a4903f600b905c80832c4406b8ad6803b36bc0b64017803a010494d80170652010400b80fd0a8a1564400837f1f3e3bf403b81f1003a061400185df0c5a354c32e8e48830b005c020837f030a18ec5b14185803a046c07e801700824f1c2ac880106fe0b9c0c280810a9a000c149862d02ce26841bc8a191092275c4ea8e791cb2344448e8f2f1a5e53b435886d70daa03e425440fd85c2010602080171ace03f40208559086503f600e80fd10aa348c02080171acd03f60208b01003a046c2ac8081080a000c008829302ce268407e88fb13aa085c18d86431811085e5938ac30ef6035c47e4041800600742ac8011002e01e4020829302ce046c04080271d3e2b9203ccd0b118e085a020c55905260074780938902ce005c316801102360204088804113aa33ec47240418ab2200468880fd0bf5005e4008559003a046c04085e900821fbc085851f10ce0c3c00180110526059c00b807913aa03f458040178f3e0de43868017046a1bca020c559003a046c2f4830f066a2c042ac801d023617a41878041066a4e241888ac701ae007408d88010ab206145aa88670ef610148144335a1220072188c167004e0202187cccd0d99007626d801c80bb3ebc69440418ab2082a00ec55903ce1564040801d00820174400830f10b61fa418885ea861f00742ac808100ba0c3c188c10b0a0e000a187c01d0ab201041aa8fe280bb05042a54041803a0b842ac805d00810a2658180d71591017600e855906d6079a00ec559003a017425c80030c5a0a4c0b380110102182c400930f02220c3c32382890dea1bc44c08e550f4e37ec1888cff0c02272c1e383cd13423b5458e88f90a761ce43ec8ae1059a07bc1af91eb082d0a262ac801d00ba12e4001862d02220a4c0b38f450102182c21e828925a227244e18e79198a15b460491d715850a2625c8081061e028c3238559003a0174001862d02220044400930f0526059c7a2818508ae3e7c19a8efd08c6267c24a84dd0c024cac00c82a30512302442442898ca2193c21f860b13ae275473c8d11117625d440589e90eee0a24617430f8ab2007402e84b9000618b408880110526059c7a2808110020614305830f26f6330c4ea83951a224b3c22b84f8861f182c54689d51dda344493f897480bb0174001428382223a3c407405d8ac6007404088010ab20a4c0b3828300ba15bc18785e10222302475e45e18022178427c430f8ab20174141829302ce007425c80811002061430580a312d20c3c70a8b1c8bc3004414980e9108a1e949dc456f8ab20a4c0b382830ade007475e84b9212a27247d38ab52af915be00e8e0a80bb0a0c25c805d01010a0e2ac829302ce007425c8801030a182c5b4856f13aa276c68880fd1d6a203c5868e5f0c8e0a0a2b7cb270ab20a4c0b384b9100215bc586909513923e9c55a8ad28adf02041498167164e25a432382830e5d158e194801d8ab2020400e86cd04161f9a020c0090416059a00ec01d100215640c280810972000c008829302ce05e405192010c160c3c2a680411e822b4c37089d4861f2c845c5896900bb1deca8f40418c1601041878b26808325a46459320803b200425c860b003a216c6808cdb01463bc200ec4b9010220042ac81850a3e16b42f080a3048600745608b0715fa2fb44ab9320803b1b6c305801d15862c8401c8bed00ba325200ec6db0c16007406b80d9159a00e45f68c951ef20ad44b887ab09de1a6a00ec60b00822b342a6801d1bd501063058f0d06760104507838912e6275c0a9839b056a068225cc5591002158c2b786571616136c5688c590c8a2c9419d8b530a3e151425c85ad1aee028c4f2827105564c82322c56f0ac6156426d86450215195e26d856f0ac6156412186cc8c8b05042a2456f8ab2079c00185631002005429780150102156414985631712028c2838ea1164a275c43c932115a106a666d81a901cd158e38c8559000600445a9856316160d6c3f587ef0bd606a427c4563946a2b4444f855901021514001829302ce03f447d89d50ac62c942a580268ac70cec78e83cd01e6421c373454b86d619e22a2c55903cd14f60348002860301941eb8300842f3c04176821687af038c001430180060c040348cc916a909c64a488ed202d082e149800280cb0f5c10584db00ca09c47d0852f8a56) (ReplayFast.packedGroup 6 0x8b414e411d80062e7c40082251612284c5ce90cb0ede06440f98397136626e44d88d111f1e3b546628e691eea3acc4b18e7f073a067c15681ab0c262ddc39a8b650c0e178c08e41ab830e0df41e0843f11d2142c39b81c2833f1d4403386d509c214442fa84c483230c2c0c88ba2823b2e740018b9f0356089458481f30e3a26cc4d889bb173633146b88e7f0c8e1af40cf811d054f1ca45cc8735045b05945b2411d959e08dc0018b9f16ee289416285cd023a37dc2e441ab80062e7c1128b090a620f645d083fd17463b5c0f989b3137226c40d58d111daa331435b86b31cd208b45ce83970ede3dd475987290fb21cdc1ce8b990e6a070c5b288e921ea0c3a116c22516120f645d083fd1746000c5cf81f302ee2cec1168ed71366344473489b10556331420c8809100e0e7439a829d16ca360c0b282e9170e2ddc187895d16462f6c2d983e31c7e11e2116c0030ed107ce0018b9f046e1c7418d41ab87b20ff476b8ba300062e7c5d08531044a2c244d989b91362344476a8cc51cd208045cd81ab173a0e5c3b789631cfe1f6439b8647030e1cd415381c316ca301c11688e6835708045cd83fd07b22e841128177167626cc6888ed706161064404838f03e606b40d5841b0a7e13f42b8441b80e62704133851b09ae05141c641f380062e7c1ec8ba1044a2c241fe8ed713663444404838f04022e6c73489b1055626e476a8cd1174614c4185841d059a10943ec87ad0e6a2d946c18165159e4b0c0f944198ed61dec3b08b990a36447437843fd86160646426819100062e7c38e84570e6e2e6c1098aec87cf331c4c143d9936e10920aac85319c234ac20c81ad02a90c2e0018b9f044a2c240db830a86370ff45cd430b80062e7c1f38ba306162e8476b83c7044a2c24344871d17360ff44d989b102ee331460e8b3b187620ac6a683d90f5a2c8c7fc9461063611d437388d30b16251c0e088b087fb000c2248b9e86170c2c1f38ba3078e000c5cf83fd00062e7c38e8b9b083626c4224c7e50e6a0a742d68b651b06398c961441b90a6106a1fec853078e0e9c67083fd092218cc36286c10b5a191c69c430b87ce2e8c1e38003173e11241f08b23061633842a1822a8617000c5cf871d06162e6a1f4c3db1c790c2e18587a30ff6259c6f4430b90a60c2a1f3c3c707ca0f7c1f483e71676006424a89b70936150464c449b909a199c5c383e516460f1c1128b09093618bc5bb8901159d126e1f3866b109a1b041fe881c892b2c8c1128b091742076c47d831b03f2115e0018b9f0e3a1c345cd444980062e7c2a0822a84bf1df412f4433a06a2bb2212c0031d85106e6628963061718d45ce42719646266c18f421f81622e8a0f9cb77046e000c5cf8a13170e257407a943b03e504d609a8432834f02740d340b1909a087c6e89427016108961128b9900062e7c39b873515da090c5b2426fa10e08fe21f86b0846f000c5cf8237047e2c8a11bc2e1046d08fe1a18ace846f000c5cf81b7161100b60018b9f0e3a1cd414e8b9b16ca05940164229a1f62b3a112c0031d610806001903083e71f944d887f510f613b412f40638fea1f944d88c1d198a28144d981291a22251c53a8659063e0c740318acd09da38ec32480fe80c71f944dd8d71136604a406b93351b66047c1128200801f059424f8b851746018c4d1800e80c707cc6c1848d0e1e0b1c33794b50b55003e5988add172a03dc58b80d701022f2c2e682770df609c460e82ab04de0c7c15889ad220e16540c3847511a624ac23e800f084a0824114806282d312342d541659b2e117c3b5891723ba398c2d685e703962f9474a841b0f0a059464e849b046e3b040568169078e08fc3dc8f491a6e1c2a11fced708ad05a611b849b1b2e072c20d8c9d08921e1422f8be51cc6179c2d691dd122e1bd43b5830b10ae059476b8e951d8202b40b48457047e3d244d0430b9b2e106c0b281cb1d2a1ee41859139092a3d247ad449b8282072a243c80913863314413820704ee1ae2219c2730719106e20d8f49046f117c0e586f5090e10cc11b870e8837072c22f8be51d2a365c4c08fcd083602b224ac1cb08be1bd42438433046e1c4220dc1411da108fe20d823f0839115e30386271f661c241bc88071392270c72c8cc5105609ba224c16b216a02b2161c647283e3eca139c2c304e5072e32d81ca8867477422f8d970cee4c7c28d88888397117c0e586f4820b1234083810508a626a421d40e986b203a21e5c02715bd0dfe2bb857b08b63b0403942b98fba15fa0e6c7dd18a904de65a849a807b2004180851c803b1124578801d08662cba00ec01d15c200f400e8ae11002005c58f81c5217502966ce8136807b1cb4593401d88ae00745938ebd002e2c7c40084491a8a32441af837e803b005c58f801d277a2c7200ec017163e0f2c12b8afd007a2b0c2248b25092a2c8414a849f00a62bc45988b1b06be15e400e903b039a000a00ec8010c0e000c00e82b90149104e41a8c051e9100763cf870b003a148c3e741cd92e225bc0158cc502ce32540e6811100320034209449597aa208422488a3163e005c22bcb2f27622c6a224c301002e2c7c1768b1a8887116410644339646038c58d43cb963616041af8d4523f90dfe578885a86f32f241e58b2e826f1354224857f137a10d409b8018866b3f44675432985c2))) (q (q (ReplayFast.packedGroup 6 0x1f944d9802b167602540488ed71742000c0238b9f046e08045cd802d00ba1f944d98d11172e3abc1008b9b008e02145cb8ba30ca202445d082251612000c5cf8237005a01743f289b31a223b5c73489b1198a28747bf802b1676284c1e084791c7e0aca042c0910006011c5cf823704022e6c016805d0fca3b5c5cb8ba313763ad44d88cc5104e021486887d50d3d0216001804701222e845cf8ed7046e08045cd802d00ba1f944d88cc517460ad41128b09136634447348b971efe26ec75a8a13010a13941e0860f0d3102561ef91da810b02440018047173e08dc1008b9b005a01743f289b1198a2e5c5d18ed7143a13a2016c10d174608045cd8225161202445d08003008e2e7c11b80a90cf629843f289b300562cec68884250336065404a8b97005a2e74798876f1eea2aa41c7838d010a20d47c186f0805b08045cd810d0006011c5cf823701522e8c33d8a610fca26c460e802d0f72092c386410d808e208433e80911d8e191c001820117362e7c11489b1198a209c3cf8d83045502a602380a90d0608045328b9a815308045cd80a900062e7c69487c52272360c21940a9808e3e04326852904021c2c5cd409184022e6c0868173170e06945d180a900062e7c1128b09084a076c0cc81b701220dac59181e31976063c59d41e3808e2e5c0018b9f0b5a173c10f85a6831f063c0cd8097034a0e9c7a484930e1e4e048508233046a105a048c10d03b6063c0cd8201173605cc5c381a500060894023800916760e9c4f182e906ca02420edc201173604340b98b87034a011c5328682834b44d4694417380062e7c14e810d008e160c33e82011736211c0ed83c710763e040b98003173e08945848b970b7200b4591833d0fca26ec75a89b1055626cc66880a904e207345bb8607264241dc0d241db84022e6c023810d0b0619f4016822516122c8c0018b9f172e16e419e87e5136230744cd9460821b02a41008b9b00062e7c1128b09008e2e5c02e82dd174607cc5c3822d05420d1c57682e91f6e076c33f821521fa2fbc076810c83b7078c4eb887904022e6c10a81db01da3d7c5f741e384022e6c17483a103c50a860018b9f04022e6c02e87e5136208b40f98b8705ba2e8c05482e9198a0aac1008b9b044a011c5cb8fb70d56078c6c682150f3e0f1c389887521f908b65918003173e08b40548003173e089458482011736017419e87e51362331416e8ba31cfe2e744dd8eb503e62e1c0238b9705420aac4d98cd119762cec1d38b77264241dc3948b990dba181c0d2c735034907ce1008b9b05ba2e8c02e80a900062e7c11b81f3164632ec1538b3a83e7011c1008b9b044a0b74162800903e502460488416858b08041b58b9a815308dc05441aba21601ea054c2011736011c32382dd1f6602a477f81aa8153000c5cf82011736191c02382dd1f662e8c1628b9d116a0c2c591836b01510c2e5bb8003173e089458482011736191c02e87e51362307466289b3025233440238b970c9e19445098a0508f20c2c3ef86d70daa54b42af84b501a227d414282fa86172ddc09486471426251c2df8b7704022e6c1128b09008e000c5678263266a03b40dc831e85bb211c89a8d871fd50b1632382011736011c162830b1f650b16323820117360894584804706162e8c16e82c516462cec16480048617211c70142dd84022e6c0018b9f0c8e01743f289b1183a33145d182a7167630243218d6480bb011c5cb8003173e171402e8b768593085438083e121fa427c08391b1236d0b160238b971f62191c15982a784022e6c0018b9f044a2c24299833d0b4616ac2d680ed0fca26c460e8f4a84e3211c3ab81cc8453000c023822516122e5c1148b9e849707e4138421f891a2d920c4c1890839076e1e390fd05c20ba435541cd908e3282042c2ef167501760238b9700062e7c2e78a611dfe2d92016c1f3008e07345d08003173e00b402e8a61046e1f944d981db010907360018b9f005a01745a881cd00062e7c023884707ca0cd40cc9101015107ce1748b3a805b0ba459d8b511d720b845d08b09072a00b20e6c215015106ae1258b64823b0b741bf408f85ba023a042c2e11611011e5a88003173e089458480850f3e047432381ab1746011c42986a90d4a3b1c41389d70e6a0a746ac8b6521ea2ddc8c38ace808f000c5cf81ab1746021408e852d0c8e1e7c1128b09039a2e1c1a087cd008e209c4eb8d59036e1ca43f287351eee2e642d68b651cc62dda0dbc003036e2e7a023c491008e3b5a0e6c11d010a20fc1638003173e1cd438e8b6518f62e6a0d5c11d010a000c5cf866b0f8a3a4208ec003173e3a4410f811d00062e7c1128b090e6e1cd438e829d15da2d945cd8141180e05945bb895d164608dc0018b9f1426266c4aa806282ef0b240cd852d00310216042811d87b22e82042c225161220041fe8ba31dae07cc4d981771a2204a459d811d1cd2021208ec237073a202432c876b0ef62ddc0e68b98810b047411281f3136626e44d881771daa331460e8b3b010a1dac3bd8b990ec20dcc7a440859a2220047638003173e1a2440380850f521eac3d68b9b0356184c1538b76835720047638003173e08945848a1306fa10fc11082b2810b20047638003173e284c4138c3b058a0f040d58943010a453c51542c580062e7c3098b77045b08041538b9a8323) (ReplayFast.packedGroup 6 0xdac03a92e5003a02048cf8845181207e424985ed13ae396470b80ed1972000a08ac4f9016904462d182470b4d02d605a8b4e821b02d45a781b700ca005c026885b1bae2d3205ac003002a020406e85af0002059c1708a7d13ae21e42c180b501ba16bc9ac40b5816a000c00a8081009a000406e85af02ce043417082e514fa21144ed8eb5014a181c3128e5d10b632445a540a589aa05d4052410d809a0054160806910b632446b340b58006005404080010b0601340b38257016a072c08880691c1e216c4eb8d2d1cb200741738b4b1e3a166a07ec00102ce06dc00440cd819a000a06ec04d16a502ee00084bc809b0c0400b804d169901ae0008167003a38a4805906b169d013602685e5199a013405d806b00061794812861b05821d1c4e9942b060d02ee02680030bca0004812861b2a4a02ec24b9398809b000c572804d0bca046c040800102ce03745a780271602394c6a18ac7129e007435a8b5881bb179430d90ef0cba21142ab404d9ace013419b8d44809b17943f780dd009a1794000816706021fe408d808106a2007407e8b4f15ca2b1c35a8f1d16b223ec72c8d1113ae52dc53e86070006191c39240fd81ba42bc02682f727e9037608d8001094501ae0b98300809b1794180830d02ca037471340458002210c09b4043805623ea00fc9d70dc63252000c1150312011402695a100024f8c5d340018312010c032806b02b2007c1f78115009a020405190a313aa34440b68f7f023a275c174801d1cd203f4303860f021a071415c80cb1e8e21e472c8fa7116616ec07b833b00023e5c182831f05fa0fac2178555037212ca086c04300ca007c1f78115009a062403581590102028c85189d51a2205b473489d71cb23e9c02282e9003a38d4482891d067215542a98a59193e03dc1f5831f03f612ca07ec1890086019400f83ef022a013403581590102028c851811d13b63ad41418e5d1ed607145b6406b808a01341084045841606240b682f5009a045400f806b0bce014c021806501fa0d7c001804505823d4c17790270886409c2bf810d283d01ae00f806b02da01346b780fc831305b4026830101ba005c42a818902760d7c84c418982da0bd400f81890bca000c0d1902483130c0400b804d21cd05b600181890602005c0c88b4d009a05b49fa419183120c0400b819105da2c120c8c301002e046c026831702762df43939506831304540268189160249d40ff80028313007c29e815905c606220c7c1c912ed06260328017009a32a458281c519d1056608a804d003e212c1ef8f90828b12c412e4125836e021208ac115024a013495c4125822a007c10b4115822a082a08ec0171dc104562ed8f4908b215f453682e31465031e313800281831b0c7928517043901ae29e8064809b01ac171804d06f6082a035c01f0a7a031c06082e3009a082c00f83ef00ca028c08a85e700060054169808105de01c4036828300a201ac3aa8607041904560268d66821b1d1c0fb40c7803e03040268003002a01a42978d668183000c105811b003e186ca9282ef2552083432f843527010136105801f009a095c060404d8416007c02682ed27620d7c6838d4500a6031c9878f530006104c0ac40c7803e0302026c043009a06dc0bc820b0bb6007c1748053018e06341678639022a066c15f8798818f040c105404d803e0134060c0e700050136021820b009a1fa42f282db19220a3400f82e9003a031c0608080818f082c3f485e5003e21fc1188835024a299432686f1032a0432060c053080a208484989d71cb203040fc86a3200621dc37b82bf1bf64ff4001404d809a000c105801f02da039a026c97d008714f400fc20b05de007c075818e803f031c0c783810716007c0c8879f023a1dac0d290e30a06303c0398299009a076c0218ab110aa06240a241db80862ac45a8404d823a063c1c581a521c6303c281876b003e06443cf857500865494001404380ca181c02686411c22010a0d2c2e3034a076c519857a83b70bbc00f81910bca000c0228f81189d06de00a8002834b06443ad81999846000a0c7c191023a3d24171818f0eba0e3414f90b5187a066422a84590f3906662bf816b1465063e7a480c78ffe000a060c31f24e62d3a00fc2e9003e3d242ed8a6d00de114422c843507e1007e7a482ef0332007c039818f0182133476d8002818303042668872803f06642ed801f0aee3d2421b92f8803f04742ed8199003e0eac133807105d23d2497c8c270872031c320401f84ce0e347a492f9184e10e400f41998bb6064408e819b0eba3f841718f49071a06640398c0f193a3cf447a85db08a210d40c685a30bee15ca0ccc06d21c6325a0c8c1910332000a0cdc503193506661368267008a409c00c838b1d91064600187751e9104761c3811c81d703ac001411d823a000a0c7c5db18d1047608e817787d2269426990270c0a05dca5e411d808a005417483f720c60474364417381ba32a208ed027289e4572086cf8312f20e32054ca330afd02563238003012a1efc03440958c8e0a6c40f83090bfd02460b38b44810b02045e5405d9e1e0472023c3a918ba1e2c2c4402d8a720df2001cb51008e2e5c0018b9f04022e6c0488ba1046e00b402e87e5136634440428b9d1e621dbc39a8191155102161128b0901222e840018b9f046e08045cd802d00ba)) (q (ReplayFast.packedGroup 6 0x25c447d8b790066127c9f281b701020134035854b018a12bc565801d0d420cec805810f0a6d01ae0288065002e06dc00092c480a30144035804d004a01e4898813127620bb4040801d0176019203cc02500f20cdc3f880fc8107130420f407980021f8c03c85e5017d01e6000807915be020c08d8310810700043f3846480f300941eb80790002059c3f1806514a2020c05fc7e70249020e0288b0700d600cc24f80250002059c08d842b0102007456086b51622274c001407980d600040b3939d1f8101460128051036e01ac4008033093e063400081670bde0022035c04d0066127c012800102ce01e4041884b00d6228c004406b804a020c425808110a201940268033093e01e400081670176007405f8b8900d611a205fc04d004a00cc24f807901062144032884b010202ec00e83550fde16b405180530002059c0608b070a7611fc3038b87168602fa060c04d004a00cc24f807901062144032884b010202ec00e800102ce01ac05fc739079502ee051804d006600040b3896913ae275472c887900562c1c5858ac10b6e28e47cb40838106000a05ac2dd00c9020e012804d195a348c019849f1bae3c948328459018207e400e87eb066e01e40008167002a038c05980e100ca0f346b280a311f6396401589d7084e2c42026c003002202ec05a8083009902ee05f8002816b000c05a802501c6019401980a307e6005401280e300ca020401980690002059c07789d526d607ac00088e0816b000c00880b5017e013405d40bf80220bb401240bb8006005405a802501c60194040800102ce2c2c05180ef13aa236205ac0250006038c0328015010200cc24f80690002059c05a90a319d203bc4ea40838006005404080250d1200440008082816b000c00a8081004a038c03286890022000405180839a0e228c1aa8730809b176c01980251ade462a019c025006601345b08075802e01461eb8064809b06dc0198081009a014400e810b0002059c012909106be4ec47358065002e028c56584010226090c5824051804a170c0f3404d806601340f382e100a200040b381410011014601285e90e890136019804d004a000400e805100ca005c5bd807518321c9c96240758066005c5058b75010200040b383cd01462de461f89d713aa254472c88791a2224244f48a950f020fac1be892324022b2c20085971c6e385c3bd842f0fbe1a4422581b90dd90146012800102ce43b49d8848300110136012852b03cd00ce02681b700662d8c012808100a20d6c683405180662d8c683800102ce2c0c012805110a2019401589d511f600cc5b183370d164062028c00102ce2c0c028803316c6009467c835f000901460198b630bb60094034800102ce0c0421586cb003a2c0c56483cd06761272019c0250002059c019804d16ce046c180842b10aa0c5c2f28081003a1fb45648b03079a0cdc015916a809b0094000909119223514425835f06b612f2019c033009a08bc012404d804a0f5c019804d036e0204028806b804a160c1468053027a0d840014051806600040b3802705c22c0a026c0f116d6019401280330002059c89882e101022c0c3d4803d8056275464a4033803a00cc01e8689004a00040b38c911a8a212c15e403d803a00cc5738ac901ee0cfc001800102ce005411e80b2806700040b385af004a01a41af8d45007a2b2450380f70006005407180b300ca0f34415883113ae275472c88791a22242470b85930aaa154c33689e91172249c3488203037e11f41bb8083025500960198b4f158e014400e80f7004a013416d8b010002059c3f18113024901a600081670fc61ff4092403380d600cc37d81e6806701ac756803300d601a4012800100a2007406e8167036e01d40328ccb1e8a10145aa8b4d14062c045a58ac7088e035c05a894911da3b7c2b48c81220618242da839107f102d6028801d010200040b38cc5183a286432187c880eb02d4035c04d036e00cc05f810280d306dc012804d0002059c0048069009a228a034c1e700a200940008167003a020420287fd134235fa028c06b0ab2079c03a805100d6005c032800300d2427c0b1849322fe041c65c407580a201ac0bc8017019a0192035c05100ea01ac5be836b02f2052c574407580660d5c02886fb1a0e079a028c06b03ce0144035804d0bd6219c0194051800600540a0805080d701ac01991712b1d01ae019917100a60b5c5ab40518002059c02680250011011601e8045159900f62db803c806701340db80bb004b01ac012821700660092022c5d116c50096012807501e100f62dd8ac8804b0094022803d06a234b46a28375021901162118024807b0144012806b00ea04dc01e81b1108634040224137836e01340e281b0804b01d40128137271e079a09bc075176201d45524025800601ac1f78075009a000400a802501024e3c6a2833706a200744d08b590f5e48c46f4406b80ea01ac0f3410d80ca02d600b8b4c80d704342f38d4300ea04349c78137016a04349c782e7026e01d4026800102ce1054421808113421ff4035923c816b01940db804d014600040b387f9016904de09b810d06a2351209bc10d0bce04764228f35090a091c63f41158c4a000a086c07524e902d6040800113420b9c05a406b9cb601aa05ad22300d501d605a8499021a14f405a86ad00a600040b3811506ba) (q (ReplayFast.packedGroup 6 0x1a4618933501020dac0594149842a1a8a09ac0511f521bcc3788ed310420f1c09381350132063c0a48091079a02cc10a89a68293039c871892e826b01443788821026a10d4931899f06d6039c05983cd012104d64109380824f0f1c0a084530cc202cc1db83cd026a024203dc0cf019a02040ba877880030b3c028876b000201ec182882101820c3a03dc76b059e01440c88001060a0e9c40f829b05063ea40394001859e014418d81910002019403a80bf01220c9c05980c5060a1fec3678c0913aa432448489d7123a41bc72c83cd019e03343b9877100f624641b8825904b616d4259830d024e18340a4833480f70f343fd876b071e207c14d828300e607b410f825106ee053418688b90b6a01ec1018e16866b193c29a8d80864f0b3c028876b03363cec84f430f861e43da191c32301b90c6e18d830486470cfc0344145855a051218dc0c5059e01443b58115103e0aa467043178ed6181c06088188623030485e42ed85360bb2187c81b050643fa186c7730ee20df2185c1750102033c04280e71cfe181c01c43098e420192182c2c501490c062d6803321ea038217bc4bf05650b3e36d82ce85eb191c0b142ed850601ca173c81b10320a0c67042dd868a01a216bc5ab0e8e124c19142d585664c3400142d3a0a223dc9cb82a6859f02fc3b68050858b1dbc05f42c182822b7a15fc2ab198a17142a6864b144221ec1f182b50b4211e202cc49300b100ee325803a81431ff4050424d8046093208ec5d902390af6332840a857301b479f40038c06000a159c5fd00050a9e2ff800285431a5c001429d89a2000a14dc62b00050a362fc8002826704cc00141398272000a09fc13f00050a0e314800284ff19cc00142718cc6000a135c65f000509a632e800284c71884001425d8c3e000a12bc61d0005092e30d8002848f134c001423b89aa000a11bc4cf000508d6400800d1efd08ce400800d101508c62e38550803f1fdc00f422f867a28120fec3d303f908b62c4937c8457123c81b422986ce08ea112c36d0149053e2f1814e843f01c42d2421d84f2024210dc35909f508667f680a4835f06bc028421798b60332108c6370a3106d60da8064841b3fdc040420b8f124902100c591016507fe4ac807483f747d403541f797ee033a0f9c21b018907ae134809083cf526405241e3a8f601aa03ec07d019d076e63e8050839f2f8403a41cb97c601aa023c047001907167e380dc8373333c06641b18c02000a0d4c5ab034b19bc00141a38c0a000a0cdc06503271c7c051419180ca1c8406e418d8ffa20aa0c4c995014905763f2871702ba51ea046c08d0fca27c45f3417b92d200ac4ea400180021bf20bcc00106f105de000838482eb00043e941738002378a0b6c00108ed059e00082d482c700041314055800201520acc0011f85052e00085bc827b000455641378002172a098c0010325026e000809a82570004193411b80020f22089c00120d1043e00089e0821b00045ec410b80024982081c001258503f600092de81e3000494340ef80022f72073c0012415038e0008d7a81c300046be40dd80022bda067c001175503360008a26818b00045ad40c18002217205fc001178502ee0008362816b00041b240b380022cb2057c00110ad02960008bc8814700045b7409f800217c2040c001172101e600085f280eb00045c0406b80022c4a034c00115b101960008bbc80a300045da404d80022f5a022c00114a900ce0008402803b15ec2bf85d9222d005e0008ec10be50056000916716b5003600690cb002a48a2006c003002a09fc7a4801504fe005c006801d02f6000400a827f002e00343fa9208803b2edc3fa8fc0802f005400e80170fea13540678602802f000400a827f002e00349044017802e2d72006c13f027213540068f3f267601cc2638018804b0004904401d802a3d2413f4017802a09fc00b801d204e05dc3118812803b005413f8f49002e181c5c1801504fe1354679801d07d200cc3378025172500ce136933b0a064f72012c00117920b8c1748f49162a2cbc679833d0c8e09ac2cc846d07850076679865f21aa03843814017802a1b2413f401180022e442278e368003000c00b8011004a0c5c019849f003a0864000806b0022005c12b80e6800300540088033093e02cc0128017062e007400080e302ce01e40408607204e2114a2784d50f3e02bc04f401d802e0b8402680330a76005c008800100d601d424f8045002a02cc032806902ce00741e6896913b63ad434c86070102028c12b82e51dfa11b439c8aeb00a22afa051c033093e0b049ef40818022005c000806b05ca0294422407985c2005a035c06b002e0044019807904ae1ce4579407983d600ca032c011004a005c1ad8d070c8e01ac012801700220c5c051879b016a009400b8011062e028c0328fb280eb009400b835b1a0e0042035c71f00650196071806480a303dc418404d8e5600ca008c02500ea0094008806501c62dda008c003002220040268033004a005c02885e103522f7a028c04d004a005c1ad8033093e3f8a026c0252536005e000804d0602014400b811b004a215469192c4809b00941eb81b7010201440268033093e00040b38065002e2c149f28b7900562754035900d01462ddc73f896908fe2dfc00e8607039d01ae000816700ca014400b8b050056) (ReplayFast.packedGroup 6 0x5ae01181f10492052c3f289b1198a18bc0b5801316be00bc795864702670a9c1598747026505ae044802303e209240a587e513623314317881d28da05ac5af802f1e56191c15381ef056505ae0cc81391aae470c1534089804607c4124814b0fca26c40448013134202ee662826516bd02660b58161079615fa044c12b0046014c05d862f103a207c16b8791072e1d1c64b857f0d52116437782b309b20264044824f0f810e5e15383cb2385004e31790ff05ae3194009874300050926317880d04d2011e3a382a680470b840db8397018a008c1d48c5d0c6e09241dc89a1008d0b4e04f821185a615ea023cb5f0256084402287e5198e011a1dcc0230772008c62e86370791008e0db80228797000c82882a680470454011833a85a70b541698576804718bc011811507950f5e7038826845b26c4662822c8797207c095842909150f26095824998ba0ea43c78461049215fa1e1c0dd07771ce405140238bc6008c04743b987720eec0a74023804621121d1c6470b560e861928e8d12050e7e39a8ac8872f0b8400a4061862607c41d98061103d09463298250830f061c6dd42d785ae1d1c00182a709e6470a16bc57b0afe1aa427982b285531bc47d484611e1e48b200dc07100de51b460783a70035057e0428fd31bd9022e3c782a8803b0454023801d19c20e9c1db802f105620a46c6864705660a9c27982371a2e15fc97f82d707050076410801d105620b4017815f070e486c0b2808a8717114498f4387822a0e1a0afc01d105600bc08a815f070f51b40cc823b106d057e4168735273d007608a881f0c8e192c15982a7003a13dc0f7821f07060e1c68e813902be00bc2bf941126361c2a1c3c115054e0acc78f8d570afe1d1c171802f1a2e0b5ca08438392c62e3a0f7c11528da1b740af81339aae15fa00ec115103e0a9c15981ef28da1b743c6824704761d6c099813902be0a8464b8019005e15fc00e84ab1f0e48f20f7c4bf03de50440b28eff240e4fcc5c741ef8ff62e3c4568eff0099022e394907a808f045441080c1103a20641c781c70c8e20ac023802f0666022c1c191e121ad071e40c881d053e0acc1538c6529b906a608a80e707d20f6c0d4809f0af60b8c3a382a70a4a000a0d4c115034a0acc153829d02720b8c18b8d1d1baa00720c7c085091a1c3c0e38d83058e1e7c05f8001031e0e1c05281ef13ae06a40598d7318123bbc0f68091078e031433083a702720e320d4c48d0e1e360c16381a883df123438781c700d2360c16381ee870f123438781c700d2360c16380cf1d1227240f7cfa703de06a608281a883df074c0598d73266a07bc0354323846e1d9a030c06106450dd63cf8375040d0e1611d8760870300ac716437f9cf22474a65856a832b3bec146401b852e08dc75280030566065400d428d84ce4be41f4828d27b90dee3068609073e0fd44884379879a253216cc2d90746099ca7d4377a676006413882b286a3091c15c835086eb1d841b9c23b1e91012e0ce8f790096209a12fc3730d3a36044b8896f0f5a1eac6888cc51cd225d47bc825e86e708d43088c3686e306747bc88270f5613ba14bc7bb052d0db63b0823700e50d96662859f1e2a11e2128c4730b2d07c60f8827704a201aa1b1c0fb01f201521b0c89109690d7e22586ec812b1fec4c18827012a02421aec54d1cfe3dac4eb89d50c2a21e48378d110eca41cc73480f90dd10d6e36e82b3046e33821abc07306ab04e4153435186160d16123826b05650d0e11b82b28303060437343418c8e4dea19bc3b70cc10a5e123876083e309dc05941e984020d0c3948ad2839b1c8438e80dc832302b40c8816523ba1ccc022846f0fca26c4662871d1782487c3fd90a2832305940c880ad82ca117c48b81f1190a0bfc05680cb1b2e2f9437a878f03a607a414b8337017e01ac0ba8341039a02143fd90a313ae3e9c17e4341836e0cee060881c866f0a5c0f882ff015a117c37a81d317ca032c0b28917190a072c0228ce6852f059422f8be5052e2f8c14cc34905750a5e0b2891703e20bfc056845f17ca1d1c6cb876b190a02fc032806b00d2020406786cf0f420cec06280b3039a0ba4042858907f6503c00141f1868207c4056874708be365c3d384f7000507c67318607068206dc0b2891708be16b42f18167068e0a640f8829702ce26c466282c311b10a5e14b81ca8533181c0b38347015e1dac6fd90b505320d143f28333066e0fb21a3c0bf014a05d47b5434582ce26cc4d88d11198a25d491088d88683117c5f2433d97de498c378433984ba207a19ac25d05650c9e38f806486371ce406e431781d60a9a186c64705650c2e12b826300e50b3e10a90fc827f04fc13882a685170f4c21f4251867601a210fc439051504d632382a680030314000876b058a029442982e68003049416780bf063601d4000821f00d60c2c0288033026a094427c817484a313e43b58c51010215346df825112910c2e41080cf0ed6181c30580a5103e0ecc18b421f826a000418d8075017e1fec41082cf0ed6087c04882c5014a0c2c1748410860b068c15384f5064109463fd8cc512361d04413421f800a04d6167805110421dac16280a50de204d40608988829b13fc14d8072826b02fc3b582cf0636000416280a5026a258c4eb8fa71cf2014437981d30de210f468a806b00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1f944dd8eb51362307466289b3025200141b3813b18220cb40bb91f5014e006c01981f10fca26cc09489b1198a30744dd8eb501720d9c002813b18220cb43238c431ae23e3c02681f1006612340b180ed064a068c25f867100920104411868f15a5010656b8041023d0cb610b81f1100239fc5958ad7162214242068e610f860a140aec37b034102e600d80a7006607c43f289b105563314621849f015230441968195210e1ff40508a31143a1ea423a892b02ee07c43f289b1055633144d98cd102ba2c7c57e8ac31642365461880b90a290cb6621832d0c8e01340b4cbf502d20c1c1928e310476068a196c0a90036029c01981f10fca099e4d88cc51886099c3fe94e484cf4dac413879f1b05097639a93a881bf001406f83851089016600280df07ba11ac02c8844832b4d94196415d855633144b4832c80b308ec02c843a826b0c940d140c19976191c06040d585660a9c34a92ec81530234002829b0506303c03982670329023600283a728da0dcc0cc401b814e006c0708a61023a07c40ed822b02ba26c4662811507b204d200dc0a7000a04ac0548115003608442ec80d513ae356412e83dd011909760f8808881ab029c9bd80db052a09749b2401b822a02a409580a7076607c43f289b1198a04d437c8115076607c43f289b1198a00bc002936b104e006c3cf8ce128da0b0c76e80d5060d04d601785d9045615ec9b5874702690ece00283b328da039442284510afd02a6171812b014e0e1c08a80e71e3e3d2422880a887b3176404c4387800a0e9c1c343d7851e001212ec3cd003905ae08a857702d615ea116c11507b9036e06d8b3c814f0e2c053829f020616b4002885304ba08b413483a90d7613c410f40a7800a26dc05343b983e22c4457e8aff07ce1f921cbcaf513062b821aac54700090cd600383551ac90b7e1cb812a814f490c17880a70e522c340aac34915a5029e05382f1000a1ca43f289b1198a41d4586825d000a214c83d8bb31dde39fc1e3864707720b7c1a98155103213dc19a43c99cfe208c32382f6814f0974002907505e2001442981f1000a1f944d88cc50e52029c39743b9814e00121c5d07500090bc612e84cb00090b7e01394e4857b0af42eb8eff05e10a7e00288530c5e029c16f82e7136e416414f8f5719c20b547204005836e00121a7c6eb0ea10cee45e8b7c86532c7c2e28b24861f002404842d7a64201a2060c9b1183a402c0768162808f1c540324005818a001402380c119b2539a152c2e9167d085e10b89f6837306e45074005818a2fa4023800505ae2d345a985c5061e2ccc0238b5f1c0e0a94472836b127d0c3e4eb8d590fca0ca419942d7808e0304a73830f008e0304a7382d721ed0ce62af85bf2a590b6e87b830f05af0a6c68e42a596be381c86c82db104d071e12e8269038d011e02380c483670b8c152405b96fa06cc587404780b6011c0a88be885234bfc41489d71ab207263f281cf0b9a0aea0a8c5dd0715016e062805b16bd050e273814280b7016c023815116662fa40a082e112d90546174805b802a016c06240ff8a8611741a7405b96be00140a882d700b60cec1dc88e51e561e7c32387850ec6097419c829101fe072485042d786760b5c1dcc33b008e00145a68b5f1c0e2d645a78f77136233144728e7f04ba191c01183b882a305444eb43bd89d618621dcc5a906710eae4fa8564875309a42d143978bba01341c5c48d1ce50db66c7811a86ab0704104401380ea02042a6810300250d3e11b85048677539c06243118282046a07fc785070a0c4415082a680b71ff402d40fb8caa03ec07f4311981e0db217fc2ef062d0b5e3c2835104ba0ce41bb823721fd08b6134833481eb04e489d404783a20312011c3551a39004e07a8068800b03140db802300260ccc0238b0116be0b5c599800506222d2c22f8165095a0bfc8f08a6105b60e3c3f286dd04590c4616b8b3300262d4c5af80230666173c3f289b1198a353c08a8047002603046c581c70c8e0f5a16bc0130622011a132c0e10fc9058639a8b66808f06dc5af80c502c200bc023812b04ca008c009816105ae275c6ac8b0116a643ec56342d78c8e04544528451213e3caa023c12b04ca04542ec857b0046011a132c16104ca1ff459942658046004c1998a610fca05844d88cc505b604ac1328f2b16aa0b5c38b8b5685af427c161c23b071509960098b5905b639fa0b0cb5f02c20312127c2e90165058609580130046045412782650bb222940b0857a84cb004c095824f04ca004c530802306661f944d88cc52125099608a802306760eac87f845b0585093e06084208493083c38841ef813e1d1c1e58576821f04e41e5810e81131ca40d787e480270224009862f0bc60eba04cc57708a23d22009c0890256026431780131b1607bc11d91128133004c09580890c5e008c889845929de15fc04c8747072e2072009c12b004642f431780130dba207c1cb81391a3907be16a82b30d5215ea044c1b7011105ae6ab82d4811303140118249011205ac34381ef1362331404485e30c5e008c2bb8e7508a21d1c15386471e922d7c0178f2a82d702242f1802302d507be1a78e0882d718bc2bb8e7502c31d1c1e54089818a008c0f8862f0492052c3f289b1198a02240b586dd0f0a004c5af802f1e562394323879f054e1d8c0b082910779) (ReplayFast.packedGroup 6 0x1f6036800716622c5c0538baf15ba174c87d89b319a204a4020801b170901b60039242805f05a4246801784fe23c2004c785000a023417682830201001e00b82e1002e001c004802f213e114c08b402f8f82002600480a7005e005c0fa806d02820ba40fb81cb0b1208740e782bb0692461c2068291136626c41c8839306d20f441e781291f1e33147308c9f143a157c29081bd0e3a138c5dd406d802e002403680048013029c0178017000e0ba4011800913d9008e1748785000a0d4c03e80db214207b4176802281b71e1400282e700a6036c36e82ed05360a0ca60928f08c61d849d2932d0a5a37340d140db800a33841da840f064608dc39193d5048901f66c782c902821eec19e402f800e221c03e8693014e001c00b82e9022a0c0401791130fca11644d8857f198a1d1c15386471cfe4de203ec007002e00bc00280ad00db014c19583530af20522020c0d719024cd41c780e6802f029c00b8f9301c200cc3f289b1198a0aac020806d00fa0b8c9bd864b01ea036c74e8737072d03d69bd8195052a0f341c140db9f560b9407a407d85c6036a036c0410366001a020c0a701c200cc00b8f930fca26ec75a89b1183a33144d981290012010403e814d00da192c106406d80fa029c0708033002e3e4c3f289b3025226c46628c1d13763ad40048041029a191c00381331d3a0b6c036860710220cec0be80331f261f944d9812919a22f9ca5180d7121a4cd20a6ce7f065a2dfa099c07d0082038400b80a7001200cc7c987e5137635c44f789b1198a26cc0948cd1022216249bd83b9258a2c645628ae3143a1944730819d08f207640ea833880fb029c00b807c82233d24177849301eb04bc03c81108083005c07080a700120014003878500663e4c3f289b3025203d4176828302023344020858e82030a3412382b881eb1b74046838f0a1901060048033008214349628aff158a0e3c73080d701cf1b740e986070942412a020c08d05360102070c007110e001c01780e101ce05940c881ca81cf038401780a7013e04540f7857a81c3005c0038115115a1f0206fc1650f8100be00d8006802f001c00b801d86aa090c19540178446001c36d80a7100207c400b8a61042e00bc06f87e5136626c466881291f1e3314070801d0c96194432782951f7e2e3c5668b7507060f4c4c187fb0f46035c6409335087e102414288c9127a0dec0ef856d0dae06ec26f875881c329840f887e5136604a46688217164a2b445858b8926ae2de406b8c81266a28840ab82850779037e01780a7002e29840f88007015a1f944d88cc504b900be003801b0f0a00147d480a905da4d74011c3370db9006e3c280051b2e0a3a00bc1f1000e029c00d8023002e4bfc01780330fca26c4662801d0c8e030438e8b2918122d02060c06d018207b417640c185b601b440886f280db00141d380f5054d00760f887e513763ad44d88c1d198a26cc094801d000900be00b8007095a0caa00ed37b151a0cb409d4017802e07c405380330fca26ec75a89b1183a33144d98129000e008c00d8005003a07b4176802f15fa0ee458290c518120e9c0738f49065a34740108493074500be053800700661f944d88cc5003a074c4d9812905f20bf41c780cb103e34743c783a102c6191c13f88f126f6087c0cc401d8de61bd43c88d1d05da0f2c19281390682058a00bc0070046006c0f880a7095a03843f289b1198a00741e3802f03ca07b413981ed1e1e079425680050552347437783b70aee15fc3a38017071a3942017c6f30dea1e443c78fcd08b20c8441a830d26f5008e0538b0b15a2006c5d481f1000e00bc0198b790fca31644d989b119a204a46628e6101b639fc0e986470de61bd421e856d0c0e008a017c007014e12b40b0401b814e001c00d806d03e200cc3f2802f0182074c0f680de805f26c46628afd218e302401740df83e21f944d98129000e0be41c782ed0db90306850800680db0014256828e80371e1400286f11f520aa4850803303a6006c0f880330fca2bf4060802f81522bfa00dc7d7071e053436e400b85920132003c01b05c2006c18980a7005e00cc3948ba515a62c345bd82a5230e26ec6b889b1198a26cc0948cd10692035c50d87fd000e421c5188ddb143a11e421f8475081a3984465888111560e440ef8fd50b420afc005856d020211146b0405d85920bac0a082e9042a209c415879f078e1c4c16790b11c9a3d6a017c0a70e52076c5698b0d1b8226c4662802f176639fc3239207022a04cc45282b31c8623da017c7290036029c0178009054900be3948ad3014e2c340ed8dc11362331400d800500da0a3c5d8805d0f52481c4138387005d01b600d82e901bd01762ec82eb00ba01b43aa909e81bf006c05380050592050404f816a817329849038cba8083303c00280e7052e0a0c14680728037046c02080b9014e006c0198e47016f26c46628cc0814300141ee8bf502c60a6c14180b70435010611480b90082029c00d80331c8e26c466282ab04ce065414a80a120a61e7c06f921e84cf310c0208177009906ae3fe90531aca402c1e681aa8453029c00d8041017200cc72389b104ce0aac6628195014208a43cf80de84cf02e4053801b0066099c723417781be05a43de81a481730b8c020c0a7003600cc0f887e51362331405c8cc10172006c053803303e2)) (q (ReplayFast.packedGroup 6 0x19c36b8e69028901660a0872e80a7191c77f9206809323cc59c4047827e011614b8570808304fc18340378f3e00045c98b2f15b608946438f96804700140eb86df0d22251a005c023021a008c028872b0146002c18881f0801706dc00080050046021402880a50ef6002c03a80cf0c16201c4e68eb5138633144e48fa71cf21cac051806b019a046c0a080b31ef2067400480690066035c99a844103ba1572005c03703e2002c08d4037836e008c042807500d60014028811b025600dc4ea804113923e9c47d80cd02a202042a68bdb028202cc7fc819d123a11e436f83aa8083000400280a5019a1964994804101220544174808101663c545ed819d08f100de0008005014a033468881290cb21b64130837d02a202042a68947006e1b7c4fa4041800a1b6413083c0804707fc0118729161a05540008005176e48145d285c51a8e0d344d9810b1a22143c73482611f8200040028bb71362331450e82931faa38fc6a54023804607fa012c0010049008e0db8023009900b60028252804704ac00081fb003a1ca45db8bb9005a2c9c0048023230e2b4a011c001000a2edc50d89b3136234446628e6904c238fc1e08365004500b6a318001176e1f944d9802b0549008e0a88b8a803b07c40a0846e801b000405280cf0c1605d47868080801300141ce861501b20e22003c00505563074662854d09da167c1f183c108f208bc58d4005801a00060028001136e0022000c007003a000406e87210e72019432d80a2803b06dc0038001061e001c00080dd061200740048001049a3d2200ec2e1036e001c000801b85d203c2004c0010235000e05c8b268003001c09280010006001c0028009003602fc00e80b3136e001c0208080803b001c00d80bf001201d400080030102001400e80650cfe0b3c4db80ed0fe6033a00ec007003602fc3678007000a000400d82070006020400480750a9a26dc0ba82e9200a024200dc001000a4154001800702ea002403a8081003600b4059401b9042000401180098002000c00d80ad000a0a7c08a82a91a3a043c1694001800e01440008007008d00060058007024a001c02880090256007400080bf02b2012424f80b3019e000c04082070ff637b44eb89d51cb221e47c788230ea2000c0ba86fb01020334002804500d203dc71b8f970aaa04542168061037e0c7a024c0070166000c0408125008301d406787f301ee01a200ec0070166002400e80850082033c0018081000a01a407b8115070e018411e80908083002400e8007010a02cc0018175010201d4016c2d70006001c0678081015221e4049809080130024005c1410255002600380b3001207c400280b1010a01ac02880030716000405f8159040e0a7c3fd808100d203dc03a810301ae15344a387e122da0d3c4ab887d030e0f34883910305f609f40a24003800e000c005824306aa066a005c04d0016000c1168004801701340038005000600b40b9800b019e0144042820700ea1cac05182e3012200cc03480bf0ff603345f880b3130627544ed8f8f1d6a319c050825904aa0f7432386070f860682016c003000a00b4170811d051d00b6026800500060b240bb8007000605cc02c400b85e2000a004c00510a61632001c003000a214c0e34003836e002c003800900d6000c0208075000e02fc1b580650d9e18fc36d8223010a1fec1038001019e033417480910e3e028c02489d713aa27647d3891d1f1e3b542ce825b04b209542da88c911ce077c1689057005a1f62024c2eb0ff63d0c4148647078e427c24284530b561bd421d8981020e0cc466b829d04ea12dc00c824105950106003800b06d6019405681928007002c00380850012081c05f800100d607c40018041000e0194367807501661b6c11180850ff60334034804901220f344c18de913ae27541018fa7123a3e3c2da93350b3a23241404049800e033c04287fb00ca01d405980690066033440083670182191c0d28e7f0546275c4ea89db1f4e3e3c75a9335190216743e1827b02b9010600380750166021405f87fb040e00140208bf518f607e40c78de90dea1bcc3c881268083001c0598085017e1fec00bc07500d201e4620849300ee4bbc0e980911cc20f343db4003800e002c05680a3064e002c0568053000e033c051853b016602140048207017e0004002808b022a0aa486080950f22276476a87d9059a464413980171ca203241908002802f00140d4813927b9002e00380510e56028c0058bf10099002e0038051001202fc005872b014601ac0f8804d000e01d40288085091a01a406b8017006612340b180ed064a068c25f8671104601244cb88b3023d002e00481150256176404c821080130104003800b001203c2020c11b001701b40208023000a002c020c00700da021403580b300fa019402680090122414c4eb8e791f4e01d40348033008101f6002807d0f0a3ea497282ed034a0d6a03ec02f025501b6003801b00da0194003871500a101b611583d6800f06dc003401d800a211c08c4007800e156c036801d000e029c03e80db05d249ba06dc07d000e036c1d640ad803602b206dc1410e95023622c82a080fb001c2ad80a7000e2ebc58b8add21f626cc0948cd10ba62cc4036807d170a4cd40e983ad15ba2c5c5c280d7001e01e403b86f5188210f4382407d800e01f403680ad0e95) (q (ReplayFast.packedGroup 6 0x331414a8b1d036618f2025c9b1183a33144d98d11020a059a024c01702ce01f40128a610fca26cc01580490f820594174804a820b02b4041cb2100762c7a024c31305d2363c0248b3d0f3e1b9203ec07d0d26005c012816100fa26c466280830f8102d67a4823b078902b671f81d9021d020e00b802500fa02b40b381651b0612343cf870f187602e416383c70c8e041405a812f0106058c0c58108820b123470e81050b5501f600b807d06d607c203ec01702ce00941b5807d15fa078c3f289b1198a30740768d1a80fb005c012816700fa05863f2826502ca00ca03ec017004a26cc4d88d110252331460e8c9f00fa38fc0ec80ed02c2043e08b8235029211e496983c081db059463d8d8303f21e7c18f80b901da0bd203ec9b31a2200ac00b836b164a2c643ed836b02ca00bc83c813a80b71cd403e401781261c741ff80168063177411583a8802f2f8c00b80410e3a089c594822f1136016c5c681a50062075c32a865304820914540877f073606d4087422f801208ba122c89b008213b411742419c7e0f4c4eb8e591ab251842c387e48063226c5c692ff0f5a1eac56a81b5050e26cc4d88d1102523314018811701a603042368a8109da2df47a4823b1fe5075e02081d7045f0cac8ee8b7c80b7016c18a40d5851a0bfa02dc71d036e2f0450f81a50082005c344822301aa2b5402d8b7d0b9a035c1ce9187136626c44dd8d11198a35c40e58883118600b40918735009d089e17481a48397045c0d0815d078106960e581a50e3a2d040da8114834b160c00b8689036e069438e8bc11652057c5a041a58e3a2b545a081a5022a016c2ea822f16d503561258d9905d203520f5c40708ea231444281a71c6506361258d990655062632a83d10319005e0c48315036e072c0fb8167044e09dc00b81eb0fca26cc4d88d11198a08d408b81490e3a2ca471f80c925a62a02113c1cb05322fdc38e8ad50ba604541748b4083d701042d685c50276398c195401797c6024c0b3801709022cf41c08b24802f07c400b811504f1005e0b381f1008216b42e285cf03d6398c00b8b3483d70ca40f582270701024e38e8092847b258411e41c5838a08f616e806a809726cc015804b167908be2ec909f075e031c3aa422d8f5e1b3c083816904b612ca115c48509120f849b34229890a3e52110cfa71ab20bf43f2806a843b2c6408a8afc83af3ddc66380b8830b0a9c159813912fd06062a6898480c334447c7806100b2181c17b410182020c2a0afc02b13aa23ec1e6838102323dec0eb41158056338a06ac24b0bae09a406a404b966e012c01d8b38804726cc4d88d11198a08d43ca8185043a0df200bc02b13661f9492e85cf16e62dac00b8b1c803f1dec0158379070205ec1e688fb13aa0abc8e68f1d03010066125813f068a088400c400180820214067806b00a20294066800b0ab208a40ba8081021a046c095877b0e5608ac04882e9016608b405f8159000237b40af801f0c1e18444ea855312a2344408a805f06fa2494011835e845b04341618f48845702940bd8141016508a6020800b021a0896115812a844309b41b98940843f1a1421f83d30161087606482f3017202c4327828a802f00ac47d83810dfe3592002c005002d0176002805c843700141484219800a0dfa108c00506c90676002819c840300141b84181800a06020ffc00506b907f6002825e800300041a3407b800a01ea0afc00502bd0626000818883f7000410c41f5800a0a4a0bcc00102f107be002876483db00140fe419f800a067a0f3c005090d07960028bda82db00040b641df800a39f20b3c00102cd070e00281c2830700140c141dd800a50ea0edc0051409076600282208073001401c41d7800a1b9a0eac0050f69074e00283e2838f00142cf41bb80021d220d9c005056906be0008c448353001463741a580021d4a0d0c00504c1066e0008224832b00141c4418f800a16720c3c00526d505f60028de882ef00049874173800a2fb20b5c00103cd044e002811282d300146f0415d800a19620abc00124410556002923c82a70014926414d80024a120a4c005143904ce0028dca824f00145e84125800a453a08fc005205104660028ff8822f00147344115800a1b62087c0050d7101fe002807e820f001483740f5800a129a073c0051a990386002844081b700141a540d9800a2472064c0051ef103060028f148173001441340b1800a20a2057c001178902b600080ae8153000459740a580020292053c00116b902860008b148133000456d409580022e0a049c001177d022e0008bac811300045e6407d80022dc203cc001172501de0028c6680db00045db406780021e4a030c005100d0166002874e80a7000457c404b80022d1a023c37304960aca020c025009900c61558c1d1f2e209411c4025836e490c00291f500160094018872914362e94095822b00a629845c587e50dca26cc4d88d590f3e1f446888cc502a60db44ba8e690402183c1e0804a8063046c01291f500160164394812b00822cfc015803113aa011a020c00b04960102018c2df0e5200948fa81af0061011e095824b0ed61f440238141266d0166095815100b2275c6ac808880b30004002800b23ea009408d872920f604ac0a88b8b176649141258e7f12c62f6c323865500b20d9c15984bf011226cc6888f8f0e9e) (ReplayFast.packedGroup 6 0xe403286cf0102153406680a5001226140898133152227544e486130caa194c10f811706f900e600780bf014a0b1424f80750102153403287a90d1201ac0668103030203d44ab899d13aa004c0588319024a0ab43ec816d031e0e741cd89971cf2050a01bc00f00d6021400e8075004a00a40488065021a00040e68005800a0c2c01b911f00e600860d6813902e20bbc01080c2806f1e1c07f40298102019406680a500560e544ea8189210e079413789c91f4e044c17d86d10da6034402a402784d2009c03882b90f1208ec12380d4804b003c03281cd004a003c00e807500ca0434000806b014a01a401b82c5017e1b3c06b82230b0602143d48689019a029417480b304d201840048029023e23ec4c5899d13aa0e6c07980b906de142c28981c30d1a31ac4738613040616d40994037800a009a014c20507a605f2013c26906160d0c1ab4025801e007403a808500ca1ea403580a5012200ac1c089d5016602e43238069213e035c013809b0c0e0b1411d82b2803b0004006c00f021a01948ee8192800b1e2416c400180021b6c00780cf010a02940148075000a02040ba801b001a325200dc081014a0094035400d801e0294305806b00d228a46518230800b003c00280f100520074088800f0036001600780cf014a00a403a860b003a000436d808500d60334002808102ea480401680b3001a01ec00480db07a60f5410081fd03be0e6c2724005803a00040078029010a01ac1b580b3000a360c5fa8c7b042600bc3e693d1012e36bc0b184bb26ee068a014c01d0002003c0b280a30636003c0678001003a0594051853b010a01ac06680a5005202040ba80ef005a02cc01b8c9513ae27544ed8e5910f2344475a8235022e1a7c4ee809d0c6203dc12882b10c7900de007806b000200740148175014a02140678081005a02cc0bd809102ca03bc05182ef00d2027c07b80371cba25cc4b78e5910f2461444a831e806f081c303857b21de0dd47608c9c805b02941748d8f01221e7c01e4029810a02941b580b300520e0404880b502ee0f147a44029814a1e7c79b870d1e9207e404880431ac900760078065039a003c04280650f52000436d80cf00d6029400e808102ea1c7c64a80a313aa00ac048802500ea06446cb8c9d074a04e40638199054e091c3af89e30c9900963058038803b088c00780cf00d6029400e80750c1601a401980d7004e0244127800f00ca1c7c052806b019e182c06b81950736002404280650f52000436d80cd004a1df40d08e1119fe2724328864f07a639e44c682210812051c7f3832f125a11ec3408706804b0f041f580251246275c73c82190ada153c2264027872a0652012c0c9033a075423c401d801e01940008017922e064a007c1b7002e003c0508025003a016a012c00f0096005c012800f01121bec1118027015200a403c802d02d602543f2812701f626cc4d88129198a30740e3819d010e23540dd819b037a0822016c00f002e059402d4029801e005c01b815100b5009e0a0805a801f003c0f880270d26005c0a08d1a804f0124007c00f0ab6003c646803b001e009c016803f136626c44dd8d11198a30746b882e9041a079408189ef1aaa07640ce8028805b003c00b80df004900a623c81cb1d01009e01389ec801f00ec0078b17160e2b0466e89b1198a07944dd8d71055630744d98f8f1a2233442e08017004a088c01b86890df601f457e819d018203dc78e808708122bfc46a893d00522c0c2388c4d063e07e41048f5d038206fc42c812702d2191c5828047162100a60ce81e5018210fc460888101ee127c0b2804f160a04840ee802c801f005c012803b00522b745ca8cdd136600ac5a482e9001e1d2a014c03b002e00dc03e802900a6018c045801900b9022e0a587e51362307466281d91366344408b8f8f0252045410b873515922d8c5b6939f01ee08e406981e50ede39fc759819f063e06fc0a24063802e00dc03e80290fb5014e0a5811502dd00a600b8037004a01f41118689093e059408182170fca26cc4d889bb1a2233146b8811700c604ec0e581a102ba230c014802d1eda2b0c0298acc80c7040c08a821d166e4b24915806280fb08540a0867f17de400c87e90b10156392c13881a280a70674108403b807607c4349836b002d00ee00b803702a2346c00b803700760544029874b0f82017609b87e51366344408b89bb1ae226c46628129042e00dc34482230e6a2b245b0828901a6072c0d088c3005200b40914053802e00dc1b581510f8100ee134824b057a33ba01bc1b7002e014c0f8803b02ce017453081570fca26c46628c1d055600dc05c405d8076014c00b805b03f605e44d88c1d198a059c0f8802501da02a2029c1b70076022c050809921f626c4662801702ce014c03c81571bda02bc02e82e90299014e01d801706d6012e39b8052807706dc0258d1b009600ec0f880170e6e0b02025c03b0093005c00e8349073d00ee03e8a6102ce005c01287e500922c2c583803b160a059468d404980fa29843f289bb1ae226c460e8cc5136604a46888017004a059c4f7804900962c945688b89022e38fc0ec81e501a6101c23c88c503960f040168b790efa43e40b289750196027ca1a404b94c21f944dd8d7113de26c460e8cc51366344401281670096059408b8149073e02b44dd8eb51362)))) (q (q (ReplayFast.packedGroup 6 0x14007800300120b844d081310fca02ec4d840058002002432d8001000600240078007134200440b28d150ed604c43f289b313622c6c6688d11198a00840c18b5f0d12039c0068e3f000a062411f8b4c80230004003802f09f1003e00194e6801b2ccc001c1b7001a00240018001003a019a001c001001200740018009003204f43f289b10046004434494e5032e1ca400b800e80470024017811a80330c44004400d8002000c00c8009000e0074004813d016e1f92001c0010012059400380230006178c1258e53001a053c08d800106b2083c0f0400382ce1ca40018b3e8047047400040198002002400c801d8486196a00cc0010012007409e87e5136233140038845070a1e7c39495288023002409e87e5137635c44f789b1198a042c0088018803b0004004801b85862112008c7e51366006c0088baf17722e140d789a31325004600880831649006e53087e51362307466289b31a222e545c48b8b16421e0c518878113d20f340ed83c101ce11e200ccadd15a22b0c61f8acc801306dc5f48093075a008c0268009004e095c03780188013000413c800900461a24003804d031a0074013801b04c64b1c0128844803b00fc4d989b119a234446628c1d001e008400e8189038e09ba013c04d04f2008c003818d04360f345f3401b8002006c026402584760b5200cc019046e009464e93a4804b025c13583030361008e004827914c21f944d88cc502aa0f340038295030d00860dc8a0a803f000412581ad076203940b8857f05ca0232004c58304f201341958917000e007c344800913620722004c71d0011007e0e781f70066351c30589b3136226ec0fa8cd11a22331475a88bb01c209ba00ecb7d203e4f8200dc20b00e500660388c9d046e3a9200bcb2715a6004666e8c1f1e39003e0028b20801b00042f1808e801718541cc8232800b0f346628c1d000a25a2004cb4116520f346628c1d056e00160ed80e70009001e1708000800b04641b74001800203140028001160100160028001014d00160058001066601040028735169605945a68009140606dc5af800d169e07cc7bb89b31362344408b8006801b00040db8b5f00162c6c1998041000a1cd45a58165169a1cdc5728a0302a200bc5638b5316b2008c8c3400b8002001439a8b4b0e6e05045724005800203145f48001800a002c00081f1001e003411e807d01b90036002800103e2003c0084005836e003c0328193001e01a4035800b000208f406e8019001a01d40818085002e1b6c0f88313093e006c04880050071006e03280810a9a03d43d480cd014a00ac625895713aa184c0e980b104de15244e489211cf2044ca658c308033003c0328001047a03740c9800103e200c40054017801e0432005c1b7000207c4005800f019e01ac0428017010200b40e24017801e002c00081f100230dac0e2400b836e003c03280cf014a021408687a90e2a002c03a8011010205d400d8c948023003c0c9800f019e029400580750c1602143d4800103e201ac0668011012203f401583951392272c4b889d51d3601a40198e79133227ec84381d50a923f9c23a909f127608a4116823b017d002e00780850f52033c005800f014a01ac0428081192a275401580910023000417481f08017003c00b4001836e003c0058075002203740108081000200740428019040e007c1b380bf00d6029401286550ca60ba405981ed001200a2012c00f0042020400580750a9a000400e80850032081c00f8367017e01ac06680a51cfe3dac4eb89d50c2a184c72c8d11022e0df41f588b905d202cc01281ef020e158425980f9017a0c740bf812c8017003c00880dd003a002c0b283ba8023003c01080810002007400580850032081c00f8367017e0294162806b019a0ba4059801100ea15340048027014616c403f80250caa00a40ce83d313ae275467f8e5910f2041c68881ef0c26045c35f40298a9a033405284791a92072c09689c9139e041c06c86d706c60d82013c0a500ea002411180810db61bec34480cd093e01a408180d701ee009432a8653004e275c4598e59056207aa013c21f13221cf2012cf6b0c2607fa008c2e90d12003c2ac81650496028c0a580110c8e0acc0c290b10a4e0a741248316802301a40598207017e0294162806b019a39fc7b581e713ae27541cd88791f1e056c00884e10fbe0162010c001003a003c0428019040e007c0a880a3063609a41748021012e19d46d78c7701d6068a010d38109260c1417780ea803f003c042806b014a03c4048838101660dac03e401980160074000801f003200940108045020204fa010c025223e1e2464e830b0041007e007801f0102007437d8001010a01ac05280f10122088c01588fb13aa062484381e5010e101c46a88bf00fa02cc0bd900b066a06ac2c580d91215007e005801d00021a24007808500d602942c1802701e202441b5815f0165002e00780cd014a046c0058001010a0074035812b028202cc344805100d2007c048872b01c61bec0a8824b0032020405f820702b203dc01481e50172030410f83c9110223044cb804f11663e9c72c80d901a6069c2c281208053275c4ea8e5901b23e3c0d482b1063e155403b81bf098500760078065003a064a012c2570f0e08dc1a88376803b003c0358085003a01d401280290002029401b82c5017e) (ReplayFast.packedGroup 4 0x37400b8081001e028c00580750a9a16c403f802b1cb20efc034400b8016007c00d400f80060004005800501ba059403a854d00d2006419f8e211e3a194c72c802a801b008c00180cf000e02cc04280910022028c00680750c16003c0408175006a30fa007c001000a0072006c00b001a3274063800e802300040018023001605940088075010230fc0b989d48017046c002c1b70006001400480c4800b04ac0018085002a000c000802900460504059802f010201a407b849f00a2088c048800500ea04f42a680131812275c4ea8e7910f2036468891070b2a10c449380570015004e001808100ea153403480f700a21eb43d5802b1cb221e406c8e1700261f1c363402b804600944e489d7018209ba014c6fb0003000c03281930006019408680010399009e00a80908017000c011802500a2002c3c1837c804b000c0664023814a000e00a80028003090c000402188ce000200ec4f90001006e4a78000802b0b8c00040038006006c00380148037000400d800305c23e4a00dc0090006001c0f4400580360002001c00300b6000c00280010486012a002c0030e5201b2001c0050006074200cc13100010016002800300121f0200bc00104d23eac42285ab047604d2007c00111d63272006c4c9000100260748000800b04ac001c1b70002)) (q (ReplayFast.packedGroup 2 0x841e1400f8006009c0028023004a002c001800d000205640288007016602141038983079a2754a678cff27e634447c784e102a61e0c03b839900be0df412d89650d2216d430b808100ea1a24112400d800a000c05f400b800a008c00182c4800b00540db8003018a0004001800d000e02cc0428091000a) (q (ReplayFast.packedGroup 1 0x2406e83bb0046002c0068003000a00040078007010a081c0598091079a33fc008800901ba01d430580cf02a2020435a806880230004001800f02ca) (ReplayFast.packedGroup 0 0x1b70006031400a8003001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h45 h52 h56 h58 h59 h64 h76 h105 h113 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z3912,Z909,Z909⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1772,Z2431⟩,⟨⟨Z500,Z3578,Z500,Z500⟩,⟨(R Z1295 u58 58),(R Z4050 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),(R u52 Z2604 52)⟩,⟨⟨(R u7 Z701 7),Z3773,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u89 Z1460 89),Z4120,(R u89 Z1460 89),(R u89 Z1460 89)⟩,(R Z2169 u122 122),Z2770⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z3928,Z950,Z950⟩,Z1639,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3410,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,(R Z3998 u45 45),Z1105,Z1105⟩,Z1800,(R Z2461 u64 64)⟩,⟨⟨Z552,Z3633,Z552,Z552⟩,⟨(R Z1347 u59 59),Z4067,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z746,Z3830,Z746,Z746⟩,⟨Z1508,(R Z4138 u45 45),Z1508,Z1508⟩,Z2214,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z3948,Z989,Z989⟩,Z1698,Z2379⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),(R Z4016 u76 76),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1858,Z2485⟩,⟨⟨Z625,Z3686,Z625,Z625⟩,⟨Z1384,Z4084,Z1384,Z1384⟩,Z2042,Z2701⟩,⟨⟨(R u1 Z808 1),Z3868,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1530,Z4157,Z1530,Z1530⟩,Z2233,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3317,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3964,Z1032,Z1032⟩,Z1736,Z2411⟩,⟨⟨Z454,Z3522,Z454,Z454⟩,⟨(R u121 (R u89 Z1246 89) 121),Z4033,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,(R u6 Z1914 6),Z2547⟩,⟨⟨(R u70 Z667 70),Z3742,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1422 u76 76),Z4102,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2130,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z872,Z3896,Z872,Z872⟩,Z1565,Z2257,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3180 u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z3916,Z921,Z921⟩,Z1625,Z2340⟩,⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z3986,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2435⟩,⟨⟨(R Z521 u76 76),Z3591,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u89 Z1301 89),(R Z4054 u45 45),(R u89 Z1301 89),(R u89 Z1301 89)⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R u71 Z714 71),Z3780,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1468,Z4124,Z1468,Z1468⟩,Z2181,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z961 52),Z3934,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1821,Z2467⟩,⟨⟨(R Z601 u5 5),Z3644,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u89 Z1351 89),Z4071,(R u89 Z1351 89),(R u89 Z1351 89)⟩,(R u71 Z2002 71),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z768,Z3839,Z768,Z768⟩,⟨Z1514,Z4142,Z1514,Z1514⟩,(R Z2221 u123 123),(R u56 Z2811 56)⟩⟩,⟨⟨⟨Z141,Z3296,Z141,Z141⟩,⟨(R Z1000 u116 116),Z3952,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1710,Z2387⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3488,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u71 Z1156 71),(R Z4020 u76 76),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1391,Z4089,Z1391,Z1391⟩,(R Z2062 u120 120),Z2710⟩,⟨⟨(R u65 Z824 65),Z3876,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1545,Z4165,Z1545,Z1545⟩,Z2237,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,Z1744,Z2415⟩,⟨⟨(R Z469 u76 76),Z3546,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u121 (R u89 Z1255 89) 121),Z4037,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,(R u6 Z1921 6),(R u52 Z2554 52)⟩,⟨⟨(R u70 Z674 70),Z3754,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1430,Z4106,Z1430,Z1430⟩,(R Z2141 u58 58),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z880,Z3900,Z880,Z880⟩,Z1570,Z2266,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3198,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z3920,Z929,Z929⟩,Z1629,Z2345⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),(R Z3990 u32 32),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2440⟩,⟨⟨Z533,Z3602,Z533,Z533⟩,⟨(R Z1321 u122 122),Z4058,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3793,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1486,Z4129,Z1486,Z1486⟩,Z2192,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3245,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z3938,Z972,Z972⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨(R u1 Z370 1),Z3433,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4006,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1840,Z2473⟩,⟨⟨Z609,Z3653,Z609,Z609⟩,⟨(R u89 Z1362 89),Z4076,(R u89 Z1362 89),(R u89 Z1362 89)⟩,Z2011,(R u52 Z2662 52)⟩,⟨⟨(R Z787 u76 76),Z3858,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1519,Z4147,Z1519,Z1519⟩,Z2225,Z2820⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3303,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1004,Z3956,Z1004,Z1004⟩,Z1721,Z2392⟩,⟨⟨Z431,Z3500,Z431,Z431⟩,⟨(R Z1184 u32 32),(R Z4024 u76 76),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1889,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1405,(R (R Z4093 u32 32) u45 45),Z1405,Z1405⟩,(R u57 Z2074 57),Z2722⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3880,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1550,Z2241,(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3974,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,Z2420⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4041,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R u70 Z1935 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z682,Z3759,Z682,Z682⟩,⟨(R Z1450 u25 25),Z4111,(R Z1450 u25 25),(R Z1450 u25 25)⟩,Z2156,(R u56 Z2756 56)⟩,⟨⟨Z889,(R Z3904 u76 76),Z889,Z889⟩,Z1578,(R Z2274 u76 76),(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3205 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3924,Z939,Z939⟩,Z1635,(R Z2353 u45 45)⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z3994,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,(R Z2456 u64 64)⟩,⟨⟨Z539,Z3613,Z539,Z539⟩,⟨Z1339,Z4063,Z1339,Z1339⟩,Z1979,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1491,(R Z4133 u45 45),Z1491,Z1491⟩,(R Z2196 u59 59),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z3944 u76 76),Z982,Z982⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1849 u116 116),Z2480⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,⟨Z1377,Z4080,Z1377,Z1377⟩,(R u56 Z2025 56),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1525,Z4152,Z1525,Z1525⟩,Z2229,Z2843⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3313,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3960,Z1019,Z1019⟩,Z1727,(R Z2406 u45 45)⟩,⟨⟨Z440,Z3512,Z440,Z440⟩,⟨Z1200,(R Z4029 u76 76),Z1200,Z1200⟩,(R Z1901 u69 69),Z2511⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1412,(R Z4097 u32 32),Z1412,Z1412⟩,Z2117,Z2726⟩,⟨⟨Z856,Z3884,Z856,Z856⟩,Z1561,Z2251,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3335,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,Z1763,Z2425⟩,⟨⟨Z490,Z3572,Z490,Z490⟩,⟨(R (R Z1291 u25 25) u58 58),Z4046,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1944 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3765,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u89 Z1455 89),Z4115,(R u89 Z1455 89),(R u89 Z1455 89)⟩,(R Z2165 u105 105),Z2762⟩,⟨⟨Z898,Z3908,Z898,Z898⟩,Z1586,Z2311,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3168,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R Z3913 u32 32),Z913,Z913⟩,Z1620,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,Z2432⟩,⟨⟨Z513,Z3579,Z513,Z513⟩,⟨(R u89 Z1296 89),Z4051,(R u89 Z1296 89),(R u89 Z1296 89)⟩,(R u70 Z1951 70),Z2606⟩,⟨⟨(R u7 Z703 7),Z3775,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1462,Z4121,Z1462,Z1462⟩,Z2170,Z2771⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3227,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z3929,Z951,Z951⟩,Z1640,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z3999,Z1110,Z1110⟩,Z1803,Z2462⟩,⟨⟨Z553,Z3635,Z553,Z553⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4068 u45 45),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z1997 71),(R u52 Z2655 52)⟩,⟨⟨Z752,Z3833,Z752,Z752⟩,⟨Z1509,(R Z4139 u45 45),Z1509,Z1509⟩,(R (R Z2217 u105 105) u123 123),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3291,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z994,Z3949,Z994,Z994⟩,Z1701,Z2380⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3470,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u71 Z1152 71),(R Z4017 u76 76),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1864,Z2486⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1385,Z4085,Z1385,Z1385⟩,Z2048,Z2704⟩,⟨⟨(R u1 Z811 1),Z3873,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1532,Z4159,Z1532,Z1532⟩,Z2234,Z2849⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3318,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z3965,Z1034,Z1034⟩,Z1741,Z2412⟩,⟨⟨Z457,Z3524,Z457,Z457⟩,⟨(R u121 (R u89 Z1249 89) 121),Z4034,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1424 u76 76),Z4103,(R Z1424 u76 76),(R Z1424 u76 76)⟩,Z2135,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z873,Z3897,Z873,Z873⟩,Z1566,Z2260,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3181 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3917,Z924,Z924⟩,Z1626,Z2341⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1079,Z3987,Z1079,Z1079⟩,Z1778,Z2436⟩,⟨⟨(R Z522 u76 76),Z3593,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u89 Z1303 89),Z4055,(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R u7 Z1967 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u89 Z1471 89),Z4125,(R u89 Z1471 89),(R u89 Z1471 89)⟩,Z2183,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z964 52),Z3935,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z4003,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,Z2468⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3645,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1353,Z4072,Z1353,Z1353⟩,(R u71 Z2003 71),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z775,Z3840,Z775,Z775⟩,⟨Z1516,Z4144,Z1516,Z1516⟩,(R (R Z2222 u105 105) u123 123),(R u56 Z2814 56)⟩⟩,⟨⟨⟨Z161,Z3297,Z161,Z161⟩,⟨(R Z1001 u116 116),(R Z3953 u32 32),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1715,Z2388⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨Z1158,(R Z4021 u76 76),Z1158,Z1158⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1395,(R Z4090 u32 32),Z1395,Z1395⟩,(R Z2063 u120 120),Z2712⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3877,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,⟨Z1546,Z4166,Z1546,Z1546⟩,Z2238,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,Z1745,Z2416⟩,⟨⟨(R Z471 u76 76),Z3547,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u121 (R u89 Z1257 89) 121),Z4038,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,(R u6 Z1923 6),(R u52 Z2557 52)⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1431,Z4107,Z1431,Z1431⟩,(R Z2142 u58 58),Z2753⟩,⟨⟨Z882,Z3901,Z882,Z882⟩,Z1573,(R Z2271 u76 76),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R Z3921 u45 45),Z931,Z931⟩,Z1631,Z2346⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z3991,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2444⟩,⟨⟨Z534,Z3603,Z534,Z534⟩,⟨Z1322,Z4060,Z1322,Z1322⟩,(R u7 Z1976 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1487,Z4130,Z1487,Z1487⟩,(R Z2193 u59 59),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3246,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3940,Z978,Z978⟩,Z1661,Z2369⟩,⟨⟨(R u1 Z373 1),Z3434,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1846 u116 116),Z2475⟩,⟨⟨Z610,Z3654,Z610,Z610⟩,⟨Z1365,(R Z4077 u32 32),Z1365,Z1365⟩,Z2016,(R u52 Z2663 52)⟩,⟨⟨(R Z790 u76 76),Z3859,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1520,Z4148,Z1520,Z1520⟩,Z2226,Z2821⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3306,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1009,Z3957,Z1009,Z1009⟩,Z1722,Z2399⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,⟨Z1190,(R Z4025 u76 76),Z1190,Z1190⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3715,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1406,(R Z4094 u32 32),Z1406,Z1406⟩,(R u57 Z2078 57),Z2723⟩,⟨⟨Z845,Z3881,Z845,Z845⟩,Z1552,Z2242,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3975,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2421⟩,⟨⟨Z480,Z3568,Z480,Z480⟩,⟨(R u89 Z1263 89),Z4042,(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R u70 Z1938 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,⟨(R Z1451 u25 25),Z4112,(R Z1451 u25 25),(R Z1451 u25 25)⟩,Z2158,(R u56 Z2757 56)⟩,⟨⟨Z892,Z3905,Z892,Z892⟩,Z1579,(R Z2275 u76 76),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3206 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3925,Z942,Z942⟩,Z1636,Z2356⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z3995,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1797,(R Z2458 u64 64)⟩,⟨⟨Z549,Z3620,Z549,Z549⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4064 u32 32),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1988 71),(R u52 Z2651 52)⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1499,(R Z4134 u45 45),Z1499,Z1499⟩,Z2201,Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z3945,Z983,Z983⟩,(R (R Z1687 u105 105) u113 113),Z2376⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1850 u116 116),Z2482⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,⟨Z1378,(R Z4081 u45 45),Z1378,Z1378⟩,(R u56 Z2028 56),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z798 1),Z3863,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1526,Z4153,Z1526,Z1526⟩,Z2230,Z2844⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3314 u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1022,(R Z3961 u45 45),Z1022,Z1022⟩,Z1730,(R Z2408 u45 45)⟩,⟨⟨Z442,Z3517,Z442,Z442⟩,⟨(R Z1212 u120 120),(R Z4030 u76 76),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1902 u69 69),Z2541⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1414,(R Z4099 u32 32),Z1414,Z1414⟩,Z2121,Z2729⟩,⟨⟨Z860,Z3885,Z860,Z860⟩,Z1562,Z2252,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3337,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),(R Z3979 u76 76),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,Z2427⟩,⟨⟨Z493,Z3574,Z493,Z493⟩,⟨(R (R Z1292 u25 25) u58 58),Z4047,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1946 70),Z2594⟩,⟨⟨(R u7 Z695 7),Z3767,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1456,Z4116,Z1456,Z1456⟩,(R (R Z2166 u105 105) u122 122),(R u56 Z2764 56)⟩,⟨⟨Z900,Z3909,Z900,Z900⟩,Z1614,Z2317,(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R Z3914 u32 32),Z916,Z916⟩,Z1622,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2433⟩,⟨⟨Z516,Z3581,Z516,Z516⟩,⟨(R u89 Z1297 89),Z4052,(R u89 Z1297 89),(R u89 Z1297 89)⟩,Z1952,Z2610⟩,⟨⟨(R u7 Z704 7),Z3776,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u89 Z1465 89),Z4122,(R u89 Z1465 89),(R u89 Z1465 89)⟩,Z2171,Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3231,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z954,Z3930,Z954,Z954⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4000,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u52 Z1811 52),Z2464⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨(R u89 Z1349 89),Z4069,(R u89 Z1349 89),(R u89 Z1349 89)⟩,(R u71 Z1999 71),(R u52 Z2656 52)⟩,⟨⟨(R Z760 u32 32),Z3835,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1510,Z4140,Z1510,Z1510⟩,(R (R Z2219 u105 105) u123 123),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3293,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z3950,Z998,Z998⟩,Z1704,Z2381⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),(R Z4018 u76 76),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1874 u5 5) u45 45),Z2487⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1389,Z4087,Z1389,Z1389⟩,(R Z2060 u120 120),Z2706⟩,⟨⟨(R Z814 u25 25),Z3874,(R Z814 u25 25),(R Z814 u25 25)⟩,⟨Z1533,Z4160,Z1533,Z1533⟩,Z2235,Z2850⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3319,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3966,Z1037,Z1037⟩,Z1742,Z2413⟩,⟨⟨Z466,Z3531,Z466,Z466⟩,⟨(R u121 (R u89 Z1251 89) 121),(R Z4035 u32 32),(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R u6 Z1918 6),Z2551⟩,⟨⟨(R u70 Z670 70),Z3749,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1425 u76 76),(R Z4104 u45 45),(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R Z2138 u58 58),(R Z2750 u125 125)⟩,⟨⟨Z875,Z3898,Z875,Z875⟩,Z1567,Z2261,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3183 u58 58),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3918,Z925,Z925⟩,Z1627,Z2342⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2437⟩,⟨⟨(R Z524 u76 76),Z3595,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1309,Z4056,Z1309,Z1309⟩,(R u7 Z1968 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4126,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2185,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z966 52),Z3936,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4004,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1830,Z2469⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3651,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u89 Z1359 89),Z4074,(R u89 Z1359 89),(R u89 Z1359 89)⟩,(R u71 Z2004 71),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z781,Z3841,Z781,Z781⟩,⟨Z1517,Z4145,Z1517,Z1517⟩,Z2223,(R u56 Z2815 56)⟩⟩,⟨⟨⟨Z163,Z3300,Z163,Z163⟩,⟨(R Z1002 u116 116),(R Z3954 u32 32),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1716,Z2389⟩,⟨⟨Z424,Z3491,Z424,Z424⟩,⟨Z1163,(R Z4022 u76 76),Z1163,Z1163⟩,Z1884,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1400 u32 32),(R Z4091 u32 32),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2067 57),Z2713⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1547,Z4167,Z1547,Z1547⟩,Z2239,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3324,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3970,Z1045,Z1045⟩,Z1746,Z2418⟩,⟨⟨Z474,Z3563,Z474,Z474⟩,⟨(R u121 (R u89 Z1258 89) 121),(R Z4039 u45 45),(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1442,Z4108,Z1442,Z1442⟩,(R Z2143 u58 58),(R u56 Z2754 56)⟩,⟨⟨Z884,Z3902,Z884,Z884⟩,Z1575,(R Z2272 u76 76),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z3922 u45 45),Z933,Z933⟩,Z1633,Z2348⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z3992,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2446⟩,⟨⟨Z537,Z3610,Z537,Z537⟩,⟨Z1328,Z4061,Z1328,Z1328⟩,(R u7 Z1977 7),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1488,Z4131,Z1488,Z1488⟩,(R Z2194 u59 59),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3247,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3942,Z979,Z979⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨(R u1 Z377 1),Z3437,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,Z2477⟩,⟨⟨Z612,Z3656,Z612,Z612⟩,⟨(R Z1373 u123 123),Z4078,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u56 Z2019 56),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R Z791 u76 76),Z3860,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1522,Z4150,Z1522,Z1522⟩,Z2227,Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3309,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3958,Z1013,Z1013⟩,Z1724,Z2401⟩,⟨⟨Z434,Z3505,Z434,Z434⟩,⟨Z1191,(R Z4026 u76 76),Z1191,Z1191⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1408,(R Z4095 u32 32),Z1408,Z1408⟩,(R u57 Z2080 57),Z2724⟩,⟨⟨Z847,Z3882,Z847,Z847⟩,Z1553,Z2243,(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3331,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z3976,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1754,Z2422⟩,⟨⟨Z481,Z3569,Z481,Z481⟩,⟨Z1269,Z4043,Z1269,Z1269⟩,(R u70 Z1940 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1453 u25 25),Z4113,(R Z1453 u25 25),(R Z1453 u25 25)⟩,Z2161,Z2758⟩,⟨⟨Z895,Z3906,Z895,Z895⟩,Z1581,Z2304,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3207 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z3926,Z945,Z945⟩,Z1637,Z2357⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R u70 Z1102 70),Z3996,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,(R Z2459 u64 64)⟩,⟨⟨Z550,Z3629,Z550,Z550⟩,⟨(R (R Z1345 u25 25) u59 59),Z4065,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1991 71),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z735,Z3827,Z735,Z735⟩,⟨Z1500,(R Z4135 u45 45),Z1500,Z1500⟩,Z2203,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z985,Z3946,Z985,Z985⟩,Z1693,Z2377⟩,⟨⟨(R Z391 u25 25),Z3445,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1851 u116 116),Z2483⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1379,Z4082,Z1379,Z1379⟩,Z2033,(R u52 Z2671 52)⟩,⟨⟨(R u1 Z802 1),Z3864,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1528,Z4155,Z1528,Z1528⟩,Z2231,Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3315 u120 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),(R Z3962 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2409⟩,⟨⟨Z443,Z3519,Z443,Z443⟩,⟨(R Z1213 u120 120),(R Z4031 u76 76),(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1905,(R u52 Z2544 52)⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1416,(R Z4100 u32 32),Z1416,Z1416⟩,Z2124,Z2730⟩,⟨⟨Z863,Z3886,Z863,Z863⟩,Z1563,Z2254,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3339,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1065 6),(R Z3980 u76 76),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,Z2429⟩,⟨⟨Z495,Z3575,Z495,Z495⟩,⟨(R (R Z1293 u25 25) u58 58),Z4048,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1947 70),(R u52 Z2595 52)⟩,⟨⟨(R u7 Z697 7),Z3769,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1457,Z4117,Z1457,Z1457⟩,(R (R Z2167 u105 105) u122 122),(R u56 Z2767 56)⟩,⟨⟨Z903,Z3910,Z903,Z903⟩,Z1616,(R (R Z2323 u105 105) u125 125),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3179 u58 58) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,Z3915,Z919,Z919⟩,Z1624,Z2329⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z3985,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2434⟩,⟨⟨Z519,Z3589,Z519,Z519⟩,⟨(R u89 Z1298 89),Z4053,(R u89 Z1298 89),(R u89 Z1298 89)⟩,Z1958,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u89 Z1466 89),(R Z4123 u45 45),(R u89 Z1466 89),(R u89 Z1466 89)⟩,Z2177,Z2785⟩⟩,⟨⟨⟨Z35,(R (R Z3232 u59 59) u64 64),Z35,Z35⟩,⟨(R u52 Z955 52),Z3933,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2466⟩,⟨⟨Z583,Z3642,Z583,Z583⟩,⟨(R u89 Z1350 89),Z4070,(R u89 Z1350 89),(R u89 Z1350 89)⟩,(R u71 Z2000 71),(R u52 Z2657 52)⟩,⟨⟨(R Z763 u32 32),Z3837,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1511,Z4141,Z1511,Z1511⟩,(R (R Z2220 u105 105) u123 123),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3294,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z999 u116 116),Z3951,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1707,Z2382⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3483,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u71 Z1155 71),(R (R Z4019 u32 32) u76 76),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨Z633,Z3701,Z633,Z633⟩,⟨Z1390,Z4088,Z1390,Z1390⟩,(R Z2061 u120 120),Z2707⟩,⟨⟨(R u65 Z821 65),Z3875,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2236,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,Z1743,Z2414⟩,⟨⟨(R Z468 u76 76),Z3545,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u121 (R u89 Z1252 89) 121),Z4036,(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R u6 Z1920 6),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z673 70),Z3750,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,(R Z2140 u58 58),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z878,Z3899,Z878,Z878⟩,Z1569,Z2263,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3184 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z3919,Z928,Z928⟩,Z1628,Z2343⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),(R Z3989 u32 32),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,Z2439⟩,⟨⟨Z528,Z3596,Z528,Z528⟩,⟨Z1312,Z4057,Z1312,Z1312⟩,(R u7 Z1971 7),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1481,Z4127,Z1481,Z1481⟩,(R Z2191 u59 59),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z967 52),Z3937,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u1 Z1655 1),Z2367⟩,⟨⟨Z368,Z3432,Z368,Z368⟩,⟨(R u7 Z1126 7),Z4005,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1834,Z2471⟩,⟨⟨Z607,Z3652,Z607,Z607⟩,⟨(R u89 Z1360 89),Z4075,(R u89 Z1360 89),(R u89 Z1360 89)⟩,Z2005,(R u52 Z2661 52)⟩,⟨⟨(R Z786 u76 76),Z3854,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1518,Z4146,Z1518,Z1518⟩,Z2224,Z2817⟩⟩,⟨⟨⟨Z164,Z3302,Z164,Z164⟩,⟨(R Z1003 u116 116),Z3955,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1718,Z2390⟩,⟨⟨Z425,Z3495,Z425,Z425⟩,⟨(R u56 Z1176 56),(R (R Z4023 u45 45) u76 76),(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1886,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1402,(R Z4092 u32 32),Z1402,Z1402⟩,(R u57 Z2072 57),Z2721⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3879,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1549,Z2240,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3325,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3973,Z1048,Z1048⟩,Z1747,Z2419⟩,⟨⟨Z477,Z3564,Z477,Z477⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4040,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u6 Z1925 6),Z2586⟩,⟨⟨(R u70 Z679 70),Z3758,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1444,Z4110,Z1444,Z1444⟩,Z2154,(R u56 Z2755 56)⟩,⟨⟨Z886,(R Z3903 u76 76),Z886,Z886⟩,Z1576,(R Z2273 u76 76),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3923,Z937,Z937⟩,Z1634,(R Z2351 u45 45)⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z3993,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,Z2450⟩,⟨⟨Z538,Z3611,Z538,Z538⟩,⟨Z1330,Z4062,Z1330,Z1330⟩,(R u7 Z1978 7),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1490,(R Z4132 u45 45),Z1490,Z1490⟩,(R Z2195 u59 59),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,(R Z3943 u76 76),Z980,Z980⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨(R u1 Z379 1),Z3439,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1848 u116 116),Z2478⟩,⟨⟨Z613,Z3660,Z613,Z613⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,Z2022,(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,⟨Z1523,Z4151,Z1523,Z1523⟩,Z2228,Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3311 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1015,Z3959,Z1015,Z1015⟩,Z1725,(R Z2404 u45 45)⟩,⟨⟨Z437,Z3508,Z437,Z437⟩,⟨Z1194,(R Z4027 u76 76),Z1194,Z1194⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1410,(R Z4096 u32 32),Z1410,Z1410⟩,(R Z2086 u45 45),Z2725⟩,⟨⟨Z854,Z3883,Z854,Z854⟩,(R Z1555 u32 32),Z2250,(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3333,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z3977,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2424⟩,⟨⟨Z484,Z3570,Z484,Z484⟩,⟨Z1286,Z4045,Z1286,Z1286⟩,(R u70 Z1941 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1454 u25 25),(R Z4114 u45 45),(R Z1454 u25 25),(R Z1454 u25 25)⟩,(R (R Z2164 u105 105) u122 122),Z2761⟩,⟨⟨Z896,Z3907,Z896,Z896⟩,Z1585,Z2306,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z3927,Z947,Z947⟩,Z1638,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3403,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),(R Z3997 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,(R Z2460 u64 64)⟩,⟨⟨Z551,Z3632,Z551,Z551⟩,⟨(R (R Z1346 u25 25) u59 59),Z4066,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1993 71),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z739,Z3829,Z739,Z739⟩,⟨(R Z1505 u32 32),(R Z4137 u45 45),(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2205,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,Z3947,Z988,Z988⟩,Z1695,Z2378⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),(R Z4015 u76 76),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2484⟩,⟨⟨Z622,Z3684,Z622,Z622⟩,⟨Z1383,Z4083,Z1383,Z1383⟩,Z2039,Z2700⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1529,Z4156,Z1529,Z1529⟩,Z2232,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3316 u120 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z3963,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,Z2410⟩,⟨⟨Z453,Z3521,Z453,Z453⟩,⟨(R Z1214 u120 120),Z4032,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u6 Z1912 6),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1419,(R Z4101 u32 32),Z1419,Z1419⟩,Z2126,Z2736⟩,⟨⟨Z868,Z3895,Z868,Z868⟩,Z1564,Z2255,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3341,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),Z3981,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1770,Z2430⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,⟨(R (R Z1294 u25 25) u58 58),Z4049,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1949 70),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z700 7),Z3771,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u89 Z1459 89),Z4118,(R u89 Z1459 89),(R u89 Z1459 89)⟩,(R (R Z2168 u105 105) u122 122),(R u56 Z2768 56)⟩,⟨⟨Z907,Z3911,Z907,Z907⟩,Z1617,(R (R Z2325 u105 105) u125 125),(R u57 Z3123 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
