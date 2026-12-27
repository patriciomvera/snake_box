import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438325 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8523595838) (lf 286739) (lf 286739)) (lf 128104447385737) (lf 3615931174303144902723) (lf 12913153249393756454942)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 119310502109321) (lf 1892455)) (node (node (lf 4093911069) (lf 3162479) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 15973843114)) (node (node (lf 93469629776035) (lf 123157785346106) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 1117015867454455960) (lf 508966138500743216))) (node (node (node (lf 13423149193) (lf 17249067249) (lf 13423149193) (lf 13423149193)) (lf 102815948431523) (lf 11953940565911115702338) (lf 53332690051105)) (node (node (lf 100065759912082) (lf 3178801) (lf 100065759912082) (lf 100065759912082)) (lf 132503030833321) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 132506252353743) (lf 16980517101)) (node (node (lf 125906229436579) (lf 139651399532616) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 122060489179290) (lf 141303419314353))) (node (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 1630279) (lf 141302345441441)) (node (node (lf 119307817394325) (lf 3178821) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 7315628109) (lf 62129453998121)) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 51132995625029) (lf 1957999)) (node (node (lf 56628540203047) (lf 2064508) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 68725718556749) (lf 2089143))) (node (node (node (lf 46731190509587) (lf 3211535) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 40136939708425) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3178845) (lf 120407194837147) (lf 120407194837147)) (lf 103366241058964) (lf 6375989323) (lf 128108474212521)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 120960574849172) (lf 132507192058031)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 17248526497) (lf 139103322218653) (lf 8389492828)))) (node (node (node (node (lf 1335443) (lf 17249067231) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 954848893111279762) (lf 3293473) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695688745) (lf 8560262142083443769540) (lf 468430992672604198)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 62128917192783) (lf 1941613)) (node (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (lf 12685058205) (lf 423388948615282762) (lf 132507192107185))) (node (node (node (lf 1417373) (lf 17249050873) (lf 1417373) (lf 1417373)) (lf 11745452195) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 18143619768329) (lf 3211577) (lf 18143619768329) (lf 18143619768329)) (lf 3691421747) (lf 13893198019) (lf 62129454243881)) (node (node (lf 6375612447) (lf 139648178307096) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 132506252353737) (lf 15906676941)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 68725987057755) (lf 8892402629997261095088))) (node (node (node (lf 5570207763) (lf 3326211) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 12027736546106405347394) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576596) (lf 3342661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661720085) (lf 15906480331) (lf 128108608659657)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 50583239802948) (lf 69826572574799)) (node (node (lf 96218610196643) (lf 126458467762266) (lf 96218610196643) (lf 96218610196643)) (lf 12819341497) (lf 123709890977997) (lf 17249018089))) (node (node (node (lf 46732801155093) (lf 3326223) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 468414498119122952) (lf 486445941139456036)) (node (node (lf 102815008776339) (lf 3162463) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 7449862223) (lf 136904835670185)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 123709622493337) (lf 16040911055)) (node (node (lf 3837174991453258285064) (lf 131956831289446) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1153025970829459632) (lf 8265136760400524181660) (lf 68726725247036)))) (node (node (node (node (lf 1122313) (lf 17114718399) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 30238650343447) (lf 3309861) (lf 30238650343447) (lf 30238650343447)) (lf 1369155862660481064) (lf 8560262142083443769480) (lf 15638257831)) (node (node (lf 14832345243) (lf 100065759117336) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 55528894341157) (lf 1638472) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 122610379350219) (lf 132507191877809))) (node (node (node (lf 385055) (lf 141303956250849) (lf 385055) (lf 385055)) (lf 1417261) (lf 125907840344261) (lf 123710025179345)) (node (node (lf 252219172996677640) (lf 3178813) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959873587) (lf 1679437) (lf 66528037642341)) (node (node (lf 4228112407) (lf 109962437656616) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 1080987069898670280) (lf 139104396091621)) (node (node (lf 1026919682631049378) (lf 138552693194836) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12819325087) (lf 51133398294557) (lf 811091))) (node (node (node (lf 3025491222364862709779) (lf 3227913) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906250925) (lf 127007486189767) (lf 6778806339)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 270245118056103956) (lf 14832738501) (lf 132506789404841)) (node (node (lf 53328528777241) (lf 119858847760436) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 50583239688212) (lf 13503521126143398363182)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (lf 12819308705) (lf 139103053766869) (lf 16712016057))) (node (node (node (lf 10182981059645553156114) (lf 3277077) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11879702699) (lf 119310502125765) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3195235) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253416822489110) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 136904298930377) (lf 9372026984762097385646)) (node (node (lf 92919941079177) (lf 136355548954736) (lf 92919941079177) (lf 92919941079177)) (lf 1153024871049330848) (lf 1826911) (lf 140754468831452)))) (node (node (node (node (lf 145140367032329) (lf 141304359002353) (lf 145140367032329) (lf 145140367032329)) (lf 1342097980676988962) (lf 55531042054213) (lf 1144037465621381278)) (node (node (lf 100615582834835) (lf 3162411) (lf 100615582834835) (lf 100615582834835)) (lf 11879702697) (lf 1486237360290627659) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 1245208) (lf 12684861589) (lf 12684861589)) (lf 11511025036863824265240) (lf 114912858317001) (lf 13429734148748914294828)) (node (node (lf 99517145063587) (lf 126457259802696) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 122060556427466) (lf 141303419347153))) (node (node (node (lf 1433759) (lf 9482770506747171700960) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 1026932878649893058) (lf 141302345490593)) (node (node (lf 101715094462601) (lf 3211583) (lf 101715094462601) (lf 101715094462601)) (lf 3959840787) (lf 6241787981) (lf 66527500738601)) (node (node (lf 10805829783) (lf 123156577386536) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 5704933395) (lf 139104396091565)) (node (node (lf 56628003282983) (lf 1867876) (lf 56628003282983) (lf 56628003282983)) (lf 17114325175) (lf 68725987057749) (lf 2089209))) (node (node (node (lf 84672462880915) (lf 3260685) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488486564) (lf 126457663258823) (lf 13060754226330580041762)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 1695823) (lf 132506789388489)) (node (node (lf 10805829785) (lf 131953475846196) (lf 10805829785) (lf 10805829785)) (lf 104466222637210) (lf 121510330671253) (lf 17114734831)) (node (node (lf 819750800968704162) (lf 136354475212896) (lf 819750800968704162) (lf 819750800968704162)) (lf 12685090993) (lf 123709890928845) (lf 136904835801273))) (node (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 128107668906183) (lf 129757943210148)) (node (node (lf 1946378261) (lf 3195245) (lf 1946378261) (lf 1946378261)) (lf 12416639127) (lf 16040714443) (lf 16040960171)) (node (node (lf 3615787041520735256611) (lf 109963645616186) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107357) (lf 1117015867454554312) (lf 508967238281003088)) (node (node (lf 128105521160359) (lf 139654620758136) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 69825498701903) (lf 2089087))))) (node (node (node (node (node (lf 548883) (lf 69826371108926) (lf 548883) (lf 548883)) (lf 128105521225897) (lf 13356277955) (lf 12913288357382577569822)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 128106595131529) (lf 56631493189671)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 1712209) (lf 130857723052202)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 1794139) (lf 132507192107241))) (node (node (node (lf 630813) (lf 17249067233) (lf 630813) (lf 630813)) (lf 11611234467) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 100066162573463) (lf 3211569) (lf 100066162573463) (lf 100066162573463)) (lf 16174686381) (lf 13758980291) (lf 57731273498665)) (node (node (lf 2214846491) (lf 131951596797976) (lf 2214846491) (lf 2214846491)) (lf 12416639145) (lf 123709085556937) (lf 16175177933)) (node (node (lf 99517413531813) (lf 1736788) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 1810525) (lf 132506789224625))) (node (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 56629748359235) (lf 9445746397716005191888)) (node (node (lf 119309428007061) (lf 3195205) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 14027432139) (lf 66527500509225)) (node (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 51132995624981) (lf 69826572574823)) (node (node (lf 10846928735012546469922) (lf 2080894) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200551866543) (lf 68725718556701) (lf 1892535))) (node (node (node (lf 46732801122323) (lf 3244303) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 44535120453641) (lf 59930430971973)) (node (node (lf 102814874558611) (lf 3195229) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 7449731147) (lf 136905372803273)) (node (node (lf 15100813469) (lf 109963377180726) (lf 15100813469) (lf 15100813469)) (lf 33539064504365) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 31338833158153) (lf 136354743648356) (lf 31338833158153) (lf 31338833158153)) (lf 12416589985) (lf 139103053717709) (lf 8389492796)))) (node (node (node (node (lf 1597587) (lf 17249067199) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 1613893) (lf 140202833862863)) (node (node (lf 954862087519248530) (lf 3178789) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695672361) (lf 7969930299079227113608) (lf 495453140528185382)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 16980091061) (lf 423388948615282714) (lf 141303419363561))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (lf 12550791339) (lf 125907840311491) (lf 53332488618016)) (node (node (lf 252219172996694036) (lf 3227961) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959857203) (lf 14698537163) (lf 66527500755017)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 1008921229322191048) (lf 15906676909)) (node (node (lf 810742502202319010) (lf 126458065109076) (lf 810742502202319010) (lf 810742502202319010)) (lf 11732696719070564040734) (lf 53332555816989) (lf 9445818464107209818288))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 1468229558850871362) (lf 9445746397715736690848)) (node (node (lf 7969822186296669536392) (lf 3162439) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986916) (lf 14027432133) (lf 128108608659625)) (node (node (lf 8191210140627843104918) (lf 109963242962996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 50583239802900) (lf 69826572574767)) (node (node (lf 100616656707747) (lf 131956025983066) (lf 100616656707747) (lf 100616656707747)) (lf 12819341489) (lf 139103322218715) (lf 17249018073))) (node (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 468418346611163144) (lf 468429893160960036)) (node (node (lf 120407194820755) (lf 3211615) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 4058707078566841499718) (lf 9150666052579048063176)) (node (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 136903762026697) (lf 16040911023)) (node (node (lf 3837174995301750325256) (lf 136354877866086) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1153025970829459616) (lf 9298167940976811344028) (lf 141304224653533)))) (node (node (node (node (lf 40134926082057) (lf 17114587327) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 55531042021443) (lf 1144037465621479630)) (node (node (lf 1252017190694215698) (lf 3211559) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 97318524526761) (lf 8560262142083443753096) (lf 16040911047)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 12396644407632502292552) (lf 68727060930605)) (node (node (lf 10773132750418941878306) (lf 119860189937736) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971869) (lf 122610379350171) (lf 141303419347177))) (node (node (node (lf 647199) (lf 17249018097) (lf 647199) (lf 647199)) (lf 3020251173) (lf 125908377215173) (lf 141302345490649)) (node (node (lf 88520954929301) (lf 3195197) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 5167996997) (lf 62129454227529)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 1080987069898653896) (lf 132507057823949)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 68725718605901) (lf 811059))) (node (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 127007486173379) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524872212) (lf 15906480325) (lf 136904835915977)) (node (node (lf 1297054836638056472) (lf 123157382692916) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 103916399583387) (lf 121510599237829) (lf 13503584177088541343790)) (node (node (lf 100617059360931) (lf 125359358771296) (lf 100617059360931) (lf 100617059360931)) (lf 17248542905) (lf 121510733455517) (lf 16711884985))) (node (node (node (lf 86321931657363) (lf 3162391) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3309923) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 3422871587) (lf 136351656640566) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 123709622395033) (lf 1974385)) (node (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 53332690034767) (lf 140754468831420)))) (node (node (node (node (lf 110512261243017) (lf 141304359002337) (lf 110512261243017) (lf 110512261243017)) (lf 1342104577880981547) (lf 55531042086981) (lf 1144036915530023070)) (node (node (lf 100615985504407) (lf 3195179) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 113813212455107) (lf 1908841)) (node (node (lf 14832345237) (lf 119856968712216) (lf 14832345237) (lf 14832345237)) (lf 11511308765289750265880) (lf 132505178595533) (lf 13429788193594314162220)) (node (node (lf 125905424130211) (lf 131954818023496) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 122060556427418) (lf 141303419347121))) (node (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 1026937276696404162) (lf 123709890896033)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 7315529805) (lf 57731139051561)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 6107586627) (lf 139104127590605)) (node (node (lf 56628540153895) (lf 1884262) (lf 56628540153895) (lf 56628540153895)) (lf 17114325167) (lf 53332555767837) (lf 2040039))) (node (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 126457663250626) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524836) (lf 5436465223) (lf 132506789388457)) (node (node (lf 123705863954585) (lf 136351522422836) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 120960776315076) (lf 16175194319)) (node (node (lf 1035923583082487970) (lf 138553498501216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12685090977) (lf 139103322218709) (lf 1153058409375531192))) (node (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 119311039013061) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3244397) (lf 4093878299) (lf 4093878299)) (lf 105015642742935) (lf 14966972615) (lf 15906463915)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 16980091067) (lf 1008925627771322520) (lf 508967238281003056)) (node (node (lf 128104447402121) (lf 139654889193596) (lf 128104447402121) (lf 128104447402121)) (lf 6644342851) (lf 69825498701855) (lf 69826438225983))))) (node (node (node (node (node (lf 548899) (lf 69826371108926) (lf 548899) (lf 548899)) (lf 128104984289417) (lf 13624713411) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 128107668971721) (lf 495453140528414790)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 53331750412361) (lf 15839346858)) (node (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 52233044189211) (lf 141303419363565))) (node (node (node (lf 630829) (lf 141304224751857) (lf 630829) (lf 630829)) (lf 12550774955) (lf 117111478853827) (lf 53332622934096)) (node (node (lf 100066162565266) (lf 3309873) (lf 100066162565266) (lf 100066162565266)) (lf 16174686377) (lf 14698520779) (lf 66528037642343)) (node (node (lf 2214846487) (lf 136349643374616) (lf 2214846487) (lf 2214846487)) (lf 12416639129) (lf 132505178579145) (lf 16175177901)) (node (node (lf 125905692598437) (lf 119860995244116) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 53332555817045) (lf 9445818464107210014928))) (node (node (node (lf 1812111379) (lf 3260675) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 56630151028807) (lf 8302034753247350751392)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286629) (lf 13758980293) (lf 132506789404901)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 46734814781461) (lf 62129856897103)) (node (node (lf 10847144907794660253730) (lf 123159932829786) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551866527) (lf 105180088500219139439820828) (lf 139654621610166))) (node (node (node (lf 29139004497941) (lf 3260687) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 6375989319) (lf 136905372803241)) (node (node (lf 15100813465) (lf 116560447045686) (lf 15100813465) (lf 15100813465)) (lf 33539064504349) (lf 123709622493385) (lf 140203907735727)) (node (node (lf 2066251531580122365960) (lf 138553766936676) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248493745) (lf 139103053717661) (lf 8389361724)))) (node (node (node (node (lf 1597603) (lf 141304358756543) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 46734143692867) (lf 140202833862815)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (lf 1369121227842879528) (lf 8560226109437932765320) (lf 16040927463)) (node (node (lf 10537361557) (lf 92369177608216) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 16980091053) (lf 414381199000682522) (lf 132507192074449))) (node (node (node (lf 1679533) (lf 17249050865) (lf 1679533) (lf 1679533)) (lf 12550758563) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 252215324504653832) (lf 3277113) (lf 252215324504653832) (lf 252215324504653832)) (lf 3557187619) (lf 14698504387) (lf 66527500754985)) (node (node (lf 4228112411) (lf 100066832859176) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 1080978823360118984) (lf 16980484301)) (node (node (lf 1026915284316102818) (lf 131955623329876) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12819325111) (lf 51133398294605) (lf 9445818464106941382832))) (node (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 113812943986883) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576584) (lf 3211591) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986900) (lf 14832771277) (lf 136905372803303)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 46734747664404) (lf 69826438291535)) (node (node (lf 127004935774371) (lf 136354072559706) (lf 127004935774371) (lf 127004935774371)) (lf 12819341473) (lf 123709890977949) (lf 17249018041))) (node (node (node (lf 10182836931263069331474) (lf 3195157) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 468418346611146760) (lf 486445941139210276)) (node (node (lf 120409073901723) (lf 3277151) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 119311307448473) (lf 17114718415)) (node (node (lf 3837174995301750308872) (lf 138553901154406) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1153025970829394080) (lf 9298154428528259072156) (lf 141304224522429)))) (node (node (node (node (lf 145138219417609) (lf 140203773386943) (lf 145138219417609) (lf 145138219417609)) (lf 1400875) (lf 46734412161093) (lf 1008928926708908190)) (node (node (lf 1252030385236402194) (lf 3227943) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11879702701) (lf 1663051) (lf 16040911015)) (node (node (lf 12684894365) (lf 109961363914776) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 12396716465226540220488) (lf 68726792429645)) (node (node (lf 10773348923201055662114) (lf 123158724870216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298010295745849426076) (lf 121510733373595) (lf 132507057856721))) (node (node (node (lf 647215) (lf 17249018081) (lf 647215) (lf 647215)) (lf 4094009387) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 7315497035) (lf 62129454227497)) (node (node (lf 6375858207) (lf 1376296) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 6107603027) (lf 132507057823917)) (node (node (lf 30239321546787) (lf 1785946) (lf 30239321546787) (lf 30239321546787)) (lf 12819292335) (lf 68725718605853) (lf 679987))) (node (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 113263121064130) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 15906611405) (lf 128108608430249)) (node (node (lf 1297089471455674396) (lf 125356405981236) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 105015911211163) (lf 121510599237781) (lf 13503584176538181550126)) (node (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (lf 12819243169) (lf 139103053766861) (lf 141303956185305))) (node (node (node (lf 99516071190675) (lf 3211543) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 1286173) (lf 3342691) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 6644097059) (lf 138550679928886) (lf 6644097059) (lf 6644097059)) (lf 12685107381) (lf 136904298930329) (lf 62129856946257)) (node (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 69825498701915) (lf 140754468700348)))) (node (node (node (node (lf 11275534473) (lf 17249067261) (lf 11275534473) (lf 11275534473)) (lf 102816082665643) (lf 11953868503918762827842) (lf 1843297)) (node (node (lf 100615985488019) (lf 3244331) (lf 100615985488019) (lf 100615985488019)) (lf 16174686383) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 14832607389) (lf 123155503644696) (lf 14832607389) (lf 14832607389)) (lf 12416639157) (lf 123709085573321) (lf 13429788191944442740780)) (node (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 999920078253801626) (lf 132507057660081))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 1026937276964839618) (lf 141302345441489)) (node (node (lf 119309428007063) (lf 3309887) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579221) (lf 6241755205) (lf 66528037642313)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 6107586579) (lf 139104127590573)) (node (node (lf 56628003266595) (lf 1966192) (lf 56628003266595) (lf 56628003266595)) (lf 17114325151) (lf 68725987057741) (lf 2039991))) (node (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 1646665) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3293521) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524820) (lf 6376005711) (lf 136904835899593)) (node (node (lf 15100813471) (lf 138550545711156) (lf 15100813471) (lf 15100813471)) (lf 103366643761306) (lf 120960776315028) (lf 16175194287)) (node (node (lf 1035927981531660455) (lf 139653010145376) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 12685025441) (lf 123709890928797) (lf 2072701))) (node (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 128107132035269) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3309933) (lf 6241361947) (lf 6241361947)) (lf 12819292311) (lf 16040714439) (lf 16040681643)) (node (node (lf 11476967587) (lf 1523770) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 1117015867454554264) (lf 508967238280806448)) (node (lf 128104984289445) (lf 5570617411) (lf 69825364451407) (lf 8523726942))))) (node (node (node (node (node (lf 141841429446674) (lf 17249067247) (lf 141841429446674) (lf 141841429446674)) (lf 128105521160329) (lf 13624729795) (lf 140202833862875)) (node (node (lf 810733705035423890) (lf 3277089) (lf 810733705035423890) (lf 810733705035423890)) (lf 1450033) (lf 128107132035209) (lf 495453140528414758)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 62127843434569) (lf 15973564586)) (node (node (lf 55528088969251) (lf 131953878499386) (lf 55528088969251) (lf 55528088969251)) (lf 12685058221) (lf 51133398278171) (lf 132507192107217))) (node (node (node (lf 147339658756124) (lf 141304224751841) (lf 147339658756124) (lf 147339658756124)) (lf 102816082649251) (lf 125907571876035) (lf 53332622934048)) (node (node (lf 1253401) (lf 3178809) (lf 1253401) (lf 1253401)) (lf 1080961229026328744) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 4228128799) (lf 138548666662936) (lf 4228128799) (lf 4228128799)) (lf 16711622839) (lf 132506252353741) (lf 16980484325)) (node (node (lf 125906229469349) (lf 123159530176596) (lf 125906229469349) (lf 125906229469349)) (lf 11732412989545260630046) (lf 53332555817037) (lf 9445818464107210014896))) (node (node (node (lf 3422724115) (lf 3293443) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 1468216364308684866) (lf 9445746397716005191840)) (node (node (lf 7969714099905612644488) (lf 3293509) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 14832738507) (lf 136904835916005)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 10847144912193109418018) (lf 125358956118106) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9371806279240076607646) (lf 123709890978005) (lf 2039929))) (node (node (node (lf 46731190542357) (lf 3293455) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 468418346611163204) (lf 486445941139456068)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680295) (lf 7449731143) (lf 132506789159081)) (node (node (lf 1008894837821505688) (lf 1490998) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860085) (lf 136904298930389) (lf 17114718439)) (node (node (lf 3837174995301750325284) (lf 139653278580836) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 855787295642878112) (lf 9298167940976811344076) (lf 68726725247036)))) (node (node (node (node (lf 13020446866) (lf 17114718431) (lf 13020446866) (lf 13020446866)) (lf 8560118005452542083208) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (lf 1369155862660497452) (lf 8560262138234951729288) (lf 15638257863)) (node (node (lf 12684861595) (lf 98966247473176) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 116561655005256) (lf 55528894308389) (lf 55528894308389)) (lf 16980091037) (lf 423388398255423514) (lf 132507192074417))) (node (node (node (lf 13691617436) (lf 17249050849) (lf 13691617436) (lf 13691617436)) (lf 837765199746654370) (lf 117111747322053) (lf 123710025212065)) (node (node (lf 252219172996694024) (lf 3309881) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187603) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 1080987069898670284) (lf 16980484269)) (node (node (lf 1026919682362613922) (lf 136353669906516) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12819325103) (lf 68725718605909) (lf 9445818463007429755056))) (node (node (node (lf 5570256915) (lf 3211529) (lf 5570256915) (lf 5570256915)) (lf 12685025453) (lf 127007083520195) (lf 6913040483)) (node (node (lf 7969822190145161560200) (lf 3227975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252230719546621972) (lf 15906513101) (lf 132506789404873)) (node (node (lf 53328528793625) (lf 1474612) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 414377900465750036) (lf 69826438291503)) (node (node (lf 100617059377319) (lf 138553095848026) (lf 100617059377319) (lf 100617059377319)) (lf 12819308721) (lf 121510733455565) (lf 16712016089))) (node (node (node (lf 10182981046451145187346) (lf 3227925) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449600047) (lf 114912455614661) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 6644080675) (lf 126456051843126) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 136903762026649) (lf 17114718383)) (node (node (lf 97318121824421) (lf 139653412798566) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970560958624) (lf 9298167940976408625308) (lf 139104127525053)))) (node (node (node (node (lf 145140366901257) (lf 1153061708313116862) (lf 145140366901257) (lf 145140366901257)) (lf 32438613270563) (lf 55530505183301) (lf 1144037465621479582)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 1486230763086635074) (lf 15503777959)) (node (node (lf 14832378013) (lf 116558433779736) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 12396716473473078771788) (lf 68726792429613)) (node (node (lf 95119098552483) (lf 125357748158536) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 122610245001371) (lf 132507057856689))) (node (node (node (lf 148439304618014) (lf 17248952545) (lf 148439304618014) (lf 148439304618014)) (lf 7315234859) (lf 954875284611965122) (lf 123710025113761)) (node (node (lf 119307817394327) (lf 3162431) (lf 119307817394327) (lf 119307817394327)) (lf 3959840803) (lf 5436448837) (lf 66527500738633)) (node (node (lf 10805829787) (lf 119858042454056) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 5704933443) (lf 139104396091597)) (node (node (lf 56627600613411) (lf 1835104) (lf 56627600613411) (lf 56627600613411)) (lf 12819292319) (lf 53332555767885) (lf 6577340466))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 126457260597442) (lf 6913024035)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (lf 101716973625493) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 10805829789) (lf 126455917625396) (lf 10805829789) (lf 10805829789)) (lf 104466222637226) (lf 119311307415701) (lf 16175194343)) (node (node (lf 127005875298467) (lf 131956428636256) (lf 127005875298467) (lf 127005875298467)) (lf 17248542881) (lf 139103053766813) (lf 141303956185273))) (node (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 128107132035271) (lf 129757943210180)) (node (node (lf 2214830107) (lf 3178861) (lf 2214830107) (lf 2214830107)) (lf 12416639143) (lf 14966972619) (lf 16040960203)) (node (node (lf 6644129827) (lf 139650191573046) (lf 6644129827) (lf 6644129827)) (lf 12685107373) (lf 136903761928345) (lf 62129722499121)) (node (node (lf 101716168335497) (lf 138555109113976) (lf 101716168335497) (lf 101716168335497)) (lf 5033730115) (lf 53332690034719) (lf 139104060407996)))) (node (node (node (node (lf 13423018121) (lf 141304358904033) (lf 13423018121) (lf 13423018121)) (lf 11745468587) (lf 11953940561512800755778) (lf 53332690051153)) (node (node (lf 86871620378770) (lf 3309867) (lf 86871620378770) (lf 86871620378770)) (lf 11879686313) (lf 13893214411) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 125354526933016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 132505178595529) (lf 16175177957)) (node (node (lf 125905692565667) (lf 138551887888456) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 120960977551514) (lf 141303419314385))) (node (node (node (lf 13825851550) (lf 3195139) (lf 13825851550) (lf 13825851550)) (lf 4094009381) (lf 1026937276964864197) (lf 123709622460577)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 7315497029) (lf 66528037642281)) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (lf 9150418326558640242840) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 56628540137507) (lf 2031736) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 68725987057693) (lf 2089191))) (node (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (lf 101167217803412) (lf 7449747535) (lf 136904835899561)) (node (node (lf 10805813401) (lf 139650057355316) (lf 10805813401) (lf 10805813401)) (lf 104466155389082) (lf 118761551593620) (lf 132507192058063)) (node (node (lf 1035927981531652258) (lf 126459138850916) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 17248526513) (lf 139103322218701) (lf 68726792364093))) (node (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (lf 12282290327) (lf 16040845519) (lf 15973843146)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 1117012018828214424) (lf 508967238012370992)) (node (lf 128105521160357) (lf 6644359235) (lf 69825364451359) (lf 8523726910))))))
set_option maxRecDepth 524288 in
private def p2438325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd608382cc97e700fc5f8c0e906b1216e01388ef10b52fbe3d8866681d303a40074bed8e1219f25f5c5a913492fa631f87ae97cf1e9c26787ac97cb04f41f74be38c9e26a241fc83f000d231e47788c690830a34013884111452f86013841d10ae231648388c497bf098412f82ea97bb08ac1ab4bdb86c20d5a5ecc05b0599230e48588c297af0dec3f94bd58dd22f4e2bb87da81170154086808a97a305f40d84bcf803603125e6c4df0f012f2e0bf8356979316a43f04bc7848e0d5a5e2c1bf0cae1a1a45dc7450e8e00dc45d83a89443288401b4bc3845a0d5a5e0c18305952efe09b810b02cd2ef6085835897771dec0c1828704112ee61b087e2976f20dc29487ac976b0dd453b4bb3886219da5d8c35f06ae043c5194ac58e6a2b125d7c03710be2282465c90911952eb6334866d0ca210725d5c2b1073a0d225d4c5d10fea2e9e2cd859904ae043c5c3ca4f005d29562df8b870fc90f061e08a54974b17942f1802e9747177c2f0802e97431a7c3444b9f85be0b6c08c8088973b133c2954b9b8c9e2c0a5ccc41913252e5e0cd8678972b0a6c3b287ac97270aac15489609723043c2cf485f9212217a480c90912012e3e15582ca971b10642334b8b8d3a199a534c18f14d12e263da854a970f04043134b85872e0fb25c1c7410e012e0619b83e696ff0f9c5bec3970ffd2dee32787b696f3004c0f44b778e821ffa5bac5f516712dce3a18b6e96e31b6455e4b6f8bea1ff25b6c1a70d9619ea5b5c6cb0ced218e431803696d31d6440b4b678d8a19da5b2c03710ca240c443815296c71d043d54b618e122d7e2d187e096bb08b41af4b5b8e16199a5acc7090cf12d5e1b387e496ab203c37f4b5383760bba5a8c70b0fc12d3e59783ec969b1dc437f4b4b8106033a5a4c7090fc12ca62208b28968b016c5a24b4780fa0b825a2c40b0abd2d0e0c78a6496831c243334a6f888e29bc01b4b3f8e861ff259ec069059d2cee0dd8686967314443124b37831e0b2a59ac7210fe52cce06180bd00b12cc61cb8800965f0d843f24b2d831e0b4a595c7410f512ca63a08684964f053c3144b258b961fd2591c8190fe52b2620c8ac8964314443c04b1f863a0fc258ec4170ccd2c6e38487f6963314dc29c8a26962f016c16f483f921620fa517ca2f006d2c56288877896270aa41764b1180ca0b32587c55505c12c363848a6490a7214c0134b0b8be2192241ec6b7160520ee41e883a96130e5c1b083ec960f01a42a54b0580d20b32581c4190ccd2c0601b875110ce23bc48248d39212234a57fc405098a10f2545c82d15fe29ec39b8a8a95ff1fd43f985e515712aee2938aba94f70e3c53d4afd899e132c33b4afb95f6177c39d87f095f72a3c3f887f30bc229ea57cc4d1086d2bd6268843c95e32bc439d873d15e92bde57887390e6e2bd651c802f15e70e3c3fa4af18fe21fcc1c68a3895df0c4400980b095db04e40a283ec9473175c51c4aeb866e05940664ae98ae6192a573c38b05b92a9e08b84d5154d2b9615283e895c71c2433b45638866158a570c253005d2b7e01b83a71177219448188ba9167242c4594add8e421fc256dc1a70db62b6638f8678955313745544a8386562a0a474c90911d12b5e14c83e695ab0dd416d486986560a941f3484b806e212c4344ad386ce0d22568c5110c512b3e07785a0959b1ed42a64acb85520b3a564c51108d92b1e1c087f6958b1ccc0174ac387161fd2560c74d0ff92afe1c582da957b10cc33b4abb8e661eba55cc737154d2ade3a18ab58c9e1a12559c64f0d112ac632787430d3a1a1a557c27f007d2ab62208684955717e43148aa989be1ff2553c739005d2a962ec8aa3885e156a43dc90910f52a8640084e90ffd218601b80db10c221f6485887c953f1c2c34e8a64953b1d243fe4a9b854a0fba54cc38106b12a5e3b185210f552a5621a802e95270dec1ac4a918852156a547c73d005d2a362f887fc9517178c3f84a898be22002543c3b314312a162fa880095070a941f84a81895a168253fc5c70b3529f619c82a5042129ee1c6802e94f31d0c3ff4a77834e0b6a53ac5a90fc92256483889494e720743f84a718e4e1fca537c863119f241c4674a6d903a0e2c3f94a6b85560d9c1654a6985520c141674a67883219aa532c64f0cd1298e21a855714c30b8452fc38914bb0e1c0174a4f898e293a52dc67b0cf2134c39a802e94b319ec33c84d3086d295627e8a5494af08b43834a55850600fa529c4c9049600ba528c4c90b3d293e26487f0949b247403489529497016c2a54a49830619f2523c3590292166a522c0ef0b35290e1d88358948310642a44a3f83760baa51ec4d50dfd28ee031854a944b001c0c88a24947317540174a3787860d7a51ac385143d28ce380870704ae13240174a3184fe0602517c86110ab009c420c84110a928b641e8063107720ec0034a2b895a1c12514c06b144f001c512c027107624244294a238d6219a2510c85f1212236250fc72f0e5a00ba50ec4ab1437183c2cc4a1986ea0d6250bc39d0ffd285620c89949427129c2044a11837e0704507c007006e20fc4858860941b218401b4a0b880a1bfa504c3290199281e041855e940b069c33d4a0392ae1a944ac4a0193561a944d649ff93fe278c4f5869d13e127fe4ff89df0d4a27824ffc69f0d6227a24fec10d005d) (ReplayFast.packedGroup 6 0x4c2364d1d8d8a19e268dc70d0a1e1de2679c18f0c9e2d0c3a78cf29a33063c5c74d17831e19b268ac38f14f6293c269859f1a2a1582652cca517522702659c9f30e8627b2430c26910c12e9e3fa8ba70fe12ea665f85d50bae32ca5c8c5d10fe21c9c2e887f50fe2095c5d48b91023200bc527859f1a2b01546374b9184ae17442ae85610ad6134c21c802f080a2e42689c7c312ad333629a85490b16162440087fd01aa12cc2718ccc9a231b1c36b8d0f93aa1d0c4eb4d0d8e4e19f2685c5bb0b6e2152684c31319930aac6644d07859e15163d885450cd534162d388549a071d0c50b4d01830a062c58c4cff8b4a33f629a8b0699f714dc29c883a99f316dc6724cf78b4a290267ac53d108533ce3358a0d097e2152678c71b004e23fa5a2c18f168933be3618996968b19ac5a282ce99db14ec3db4ceb82a618aa674c1b9036e283a673c5030c493396285862499c705341f64cdf8cf619dc12a81aa95fb2bf42954cc986c6062c1654ca5994a332466f89c099c3152c0348ca899bf270c64e87fd0e821c9c37f87f10fe6293c08e85e899bb16942a54cdb8b4a2ce266cc7bd12cd335e19d87da99ab0c1451f4cd3873a0bb2668c2890efd3296309834119923292667c3a1199b0e7c5174ccb8f8624f2664ccc31381035e06b8a26998f21bc42b4cc58096163a661ccbf0bca178c659ca1f195f29ec3f94ca5994a0e5c659897d0f7226e44d189bf126a26d44a789b70626063c29a8cae800f107c00388c888930ffc26d854b0a92018c22f84b70891330615587b69967327440089c2994b32944be894f1966268a65fc7f10fea32f61c78a1e996732cc4dc4449883e2304465883b0cae112265dc87710c532e63de896c996732cc4da4cb78f7a25aa65ac1531092221a659c53505561edc32787bb137532c63de8968995f0aac3db82cf171e1944329806b00c60d8c41d8853195b16dc653c41b0a91329665289a312fa253c1558817136a14d43db89b90c9e1d9c4dd4ca592fa270c64e8c9f194a0c0c192880107420e7c4a782ab126a268c6538069059e063c4dc4ca7923a32a448d4ca5994a26bc4ec894113c627344c48ca712b532ae4418152994f16940c7880107420e7c6538311195314d42d286250c4e2aa442c888702a603dc2c54ca78c4e05341f58361171d32964be8ca5126a0c4c4a74ca5929e24d44dc82ab10020e7c1d0818f05960d841b2836307d605344d189b71947189c55585b7145d3286650830d0626251a650c92b061224b264fcc6d12cd32764e189b70bea26d264dc2b105d5326610f8702992f27642d489cc992b13c427d8490992708b45d84c9193b227c449286270c4a05440a78c8f8a1e14245174c8d88f611fc3d44c8b810a32261c482dc990f321c49683171221321e187830d1219321618b801303d9320e4ee85a913a1320609e816698ff2b1401784350cf931f613e8281030131ee4b9898918da27e263cc22d18361c0263bcc1b0dfd31d601e84f70e0e240c1174c73828e028a638c4fb08b531be0a180f098db0e744004c6b89fe1dc430bc0390c31184e30b803b0c2531a63c587930dfd1ad635a86bf13c5319e4e985a9138d319613c803e92a325b462a894691eb23d44a887e098c7157c08d855a95f7173c57d49518fc60d9c4a985a912a131861538251048a1c0262fc4050852316a55bc009156d31765ab87e10e16255262dc6ff12061cfa62cc70118af19f447cc17d11f131560c78a6a95f716442e98903005d2ade03e8a9385be0b7412981ac921712b425285910872156a47ac8f50fc124262168907895a1022481c6ff04961c1a47cc247035523d64c085a912fd23ce0c68a6491e320bc57d48ef8d3a2ada45fc3ad1525009e45f8026800f22fc003403791de00da423c8ef108d237647788dc911323bc444485992062162424c9031091211648188449087241c42148ab920e22aa447c907111d21de483887690df241c4374851920e214232cc90b0cb1238e48588f891ab242c47148b79216235244dc90b11352236485888c90db242c4364899921222da439c9091131219e48488728cb323c432c486591ea196242ec8f30cb100de433803690b3219401b402790ba009a42bc857004d212642c8026800f21240034847908e001a422c845000d210e421800691771d0c45d4b9b8d422e6a57bc82d15ed2e863278ba097ab0cf45ea4b438d462d0a5e8c24717a12f5e4148bd698a70cbc56a4bb586562ed2628c01b0199313e2558598989b12ac3824c4b86f62c92624c6490c8605942bf4aa7954e0fc2623c4ab0dfd311627f84f10f59310e3d384f30f5d310625587690dfd30fe2558500987b0e8c3ff4c3b8036033a61cc1a5005d30de37d859e986b109c071c0e3001d30ce0d286789863055c0174c2f82160faa616c71f18571bfc3d48c2989da130c2954c27884e1022612c7290dfe131433b4c2382860d62610c05d0155307e3ae8c0a954f1fcc55387f4983b08940174c1b8e461c940174c19943e1fca60bc22506ad30561bd87f30fea0d640888a1e90bf217c01b4c13805e127c37f4c1189a219f2607c759181b1c8c25286fe98171d6c01f442188d611b41fa8420981316fc603c36f0fc93016137826d05d5300e1d28c018bf620025ffc06506de0b325fec1a517f7089412c4bf985520c245fbc36f0fca)) (q (ReplayFast.packedGroup 6 0x24cc18a80690aa2349c16682cf08160d8c0c1882d127e1df43ff88611a1a24ea3bec5f90bf60e7c3fd8da910be323c42a88a1097e0a343be4d4b9a96268a588c2ab06ca2c426a5c5831b6e34f210bc82d13e21d2c2f885fb0bf2283410b831100d2283415582cf030a352a69ec06906220aac69e82ce9b6f17ec2fc839f1a9e26fa10bc2ab04620d8c51c8b070b36352406882169a9f01a418882ab1a120b3c0c28d4e9947328c49a4ccb905a24fc3a18cca9947329465188010ffa0e841cf87411b7226c441689ad0e92217c4418db69b731ff46d789f71b1720b44f887431b1536de155862702a603d41b280f7143e35141a64daf90020e7c1d08d091b6a098a651c9a3194a36bc2c189bf03cb0c4c65181e49b5f36bc4df8db58626349a6d7cdaf004a26fc1898d6c9b5f0e7c2fc85fb138220b442f8daf137936ce6478cea9b63217c6d7cc8f110633aa6d6c219069d36ae1b487e3046e0d1a668c74b19a136a61d0839f1419366e55484e708d523ce38b88f299a70ac46694ca5994a253a6cac07b023d3576400839f07421f943f086251a5a0da425d8a2e994b32946ae8d9519062d5a6cacd5d194a36a46ca8313060a366c6ca83051aba32946d58d71196136ae6ca8313194a35746d54beb8b722faa6d5cc9716ad36566ae8ca51b2a36a649c8da79ae224da6cacd5d194a365447ac8f5138a0d9c1558b57153b0d242c2880091eb0d9c6648d19138a0e7c1d0834111ea2d5c26085b510aa216c50688fd0bfa2a7438c4da58b5e2d5a6cacca51ad335a46ca4cab9a5a189c42f80ff195535a66b88d689b4325b43e189de9b2726ac3a189ac9ae316a45ab4d5d9aba25146b88305062625dc3de89f89ae335744a289dd0b0632946d08d70825704ac02580da9ae30d9c6048b570b7a332442d889f171e06141558349068e364c6b84da19aba277465289450b060d9c5ab8c090b7a36826d1c64f0d4619aa6d0c2ab171e33240c2885b113e35e41a68d9d825a35c26bcc267043135766ae8583194a35e449c8d9d1b3e0c141898d9b9b3625aa6cfc2ab06ce2d5c3f184c11992239407e83489b3b0e744b58d970626366e3de89d89b330aac1b38b570fc613046648bff11cb171442488e49b2f0d9c1558b570fc62fd4473c4c10b8a239c66480269af332946bc8d97126921761b38b570fc616f41558b8f068e1ffc120885c9b2f3654182831319b226fa6cac8011ad730246b54d93806208626b5c5f90bf62d5c2de8cc910aa35ac5064cc7998e01ba6bccd79126933962de8ce49b2305b411982188c430e7c1d082ab06ce36445ab8c090fc62e3c16685bd0482017431088551092214c42d87fd141a220443988fd0e92036c38c834d031208626c8c36716ae30243f18b8f0b7a09046c04d799af2363e1ce8cd89b0321546c08a0c9b1b0a8c3d74d8b8f8627aa6bccca51af2362618989be9b0f093c07a83949b0b061410c4d838ade24626c0c5f91a5a2aa42de8d7f996a18a269cc7bd0f7625ba610c4a50a5518861cf839d07420aac2fc862110b22834440887910aa08dc1a680db1a7230826bec4330cfd35ee2ae89ae9af3160c6b4cb570b7a30241cf83a105560d9c5c78cc91ae2061442d8d69069935b61cf83a11ad935de219855a9aeb06145134d6d9992215450685f91ad935ce216855a9ae30aac66482cd109201146b7c88101b52f665ec855c9adb22145068aa902a618a26aecca51aba355c4ee4d5d994a35746b24d6b8ffe0aac1b38269068d35a644f82189acf217c5ab85c10b8633244294d658556358e1b387e3068e1ffc3848d61842a2e0a6afc06301b53576652839d1aba355c65b4d5d9aba355c49c4d5d873e0e842c18d5713b2356e18982ab06ce2d5c3f18d09171e349c16684c1030a018c429887b10e6036c6acc2190699355e2dc8b569a5b17e4696441190be10445064d158ba21fc43fa8d15174d355664786249aa725643a189569aa31fd43f9873d1471018642f8a0d1a1635242a585490836104c4298061107d353e42f8a0d1a16353c6a4854a9a9f019c02f841190a6104441f4d4d8ca6194441f4d4b9a162c1c6a4c5370a7220fa69cc04b012934be0bf822e9947332469381851a7a34e41d0839f0ff6098a285c7270cf109b620c854c84c734bc0a98ca283cb0aac167806900c6332469387ff100217ec2fc82631a6e217c506884d11062284429887d1a16054c06d862b069e142c2878171002e0a3c0f2426384c609a413681e5069e079c06d86c310fe214400b4217842e0d326a3c3471a8b08543804d4388321aec2a487b114cd3506131826d03cd21761348a2e87f71edc2a683fb10b934f640085f90bf61ffc6938185055634f40c58185031e0aac2db8d0b1a02216c50687b70e9e09a442e83fb068e0b242a64d3d947634f429b85491a7f0fec3db4d3d908a210c440886301b609a41a748618312349c1558a3b1a7a0b244304d3d8a96154467d841b10a534ee42f8a0d10a6342c20d85509a73349c3fe87ff0bf617e41cf8d3790be218c50688531a16104469ac843147714e451d44118a6e10442a44d3385560b340318cbb85da301465d809290c30d2443083469a631524205867c9a5f220c442885f1a1634b655486249a5710643364d2984461c02693c2ab06ca01ac1664d25827a0fb2691c71f1a393486395867c9a3f) (q (ReplayFast.packedGroup 6 0x253a6dcc657036e1a1a2d3c7270d92169c3804db78ab636ce2028db1898a10e26d7c8c310aa06345d64dad8b36369e58d85609b432d5c2d1855c9b3b214442b4d978c4a04a43154c119822365a6cdc50f097e1de26cbc67d0cf21e2c36c8a0b086d362e29a85489b0b016c2b04d11809a270a65bc0430125329632789ee98f709840f5404d994a01344198c7b194a013441489db13ae32dc3ff874106ce1f8c384870b13a61c0468885a682ef05dc10c4d6d855616141a445ab90b6227c1b382ab0b5532de0268c7b073a32da6b5c7110ef131ee63d89349a7b19e433e86dd086d34ce1888b048b5729ac6ce85aa98f7013463d8ca51a7a20cc6c789bd1a660c146b54d339a661ffa6b4c28b0e261dea6b2c39d199534f60268d3d1949355642d818f1a9f23f438c4d3d98da1ff44198d051a671d0c69c4d0598da332e3de8970829f053c5174c7b93823294414804c84c7098c2cc48f58e3e19da310c2490e0101364df804d0c4224e418988f50b0631ec4d38d6507420e7c6ad4c7b8a7e0c4c2c18d968c43188442ec313126918860268c7b1b4e160c3108801154217ec604885c98f735a402648618cfa196647c87048b4f23e433c426988163432026c9b7194a0d0413487fd009a27dc6c58c7a809b270413487fd18da32940268ccb1259098e0a1859e809b01341348ca50b4e196413188611949338631484b90c4d196632c886099571b0c0098d9a8cb30c4c68487fd10021afc3a48613162236a442a839f0742323c31284bd0982345c25885d114f633ac4dc45a784d201346528cab0b4e1962131c31304c5169e652886106262c4468487fd10021afc3a4839f0742323c6d4862510aa168c2d384bd0962130468b8a7b19d6271a655c3130ffa200463685d10b32166c32c80a71a122c4458d8561080a131443086bf0e921d0c205839f0742323c6d4862510aa130465584331a2e3682655c439192329ec6754b1b821a0154043465986262184131cd090ffa1d24400839f0742098c42c877d110e3242134c9bf138224d432c804d1a122c6c3ff8c9d0be20aac2e8859b01a20d3c1a483610fee09a42f885d10b32166c2fc85fb141a226c10c84ad143e05a4654c0e5001d2c6e6848ca5193a0c5458885d10ff617e46d4882d10aa26f4258850f0d7e29ec58d877899470e74476c1bb1935196602689c10cb2329464e88ed12692fd650f87f691db0c4c3be8d090be2168c2cd80d10c3e17e42fd853f055623b43ff834f04d22834436889b043200040c2806f059d23b643086bf1945218641689bc8efb0aac5fa4659994a32744e085f10ba2166c0688935062634242fc85fb055619643ff8349069e0d841b282690fee21644438db30e4226f232cc5f90bf60e7c6d48859110e226c155882d137a36cc1b28b8f0b5736141a6404d809a26da1fdc7c313a9085e2d18cea83cb21644768600809b329402681e510020e841cf8217126e24cc29a85a519c1085e400839f07421ff410b831107f626c44d789a5105a34244d68749162236a442a8c8f0b4e18921fdccff10c227342dd85b707f5085e40087fd042e26c44d789a5062620b44d687491b52342413185ab1a09098e400839f07421ff43a48859110e0aac6488cab06ca0b3210bc801073e0e846d78ca9139907962fa85fb0bf224dc4e789a5139a19646848db503ca0e7c6d488591a16221c41681531396323c315404d994a013410b8263128620b449f87fd0e8624f463687c31259098e400839f07421ff42d1826306221df44d889af1a1220b44d686bf0e922c4450688550962130425e8a7b19d6345c4d44ceb8e4e1fda3bec31110020e7c1d087fd0b7616dc1fd89f7105a27c43a4877c87f701a41888801073e0e841558d09059e063c0c28d4f10b62b0468083fa84c720041cf83a10ffa0aac13189b1135e0c4c41689ad0e9221644438d0919222fd61b28bf49923054c647862884c71ff463685bb04c627dc6c5897284c720041cf83a11a12098a10bc9350c3e17e42fd85f10b460aac10b8311192226c44d78d090b360344588882d135a1afc65187ff069e1d043a58215141a226c42a8701043212f4393818502ee19ac4d44ca38ff636a43bc84c110a9324618885f90bf6160c32c89f719221ffc41689f10e961df63be8a0c99230c442fc8da90efb33246854217934626fc2fc85831a12342c6d481e4809b32941a0877d009a31b463d892d12ca32446d7404d855617ec2fc804d128224cc4968ca1073a285c51d8cbb193630140348b07141a0b3c0b58d48809b17e42fd8583055601341888217135e2594684839d142e2c441768c9b180a023c0da8a0d10fa226c06d8dac842f160c32c89f712e6085c50b46598bf217ec6a7839f1a7901362fc85fb0556328c4d7896506260e7450b8cbb05da326c60280010006010c02681bb141a0b3c3db818f0cb1328e2fc85fb0b06328c4fb8973073a0c1450b8d3306ca0d8c41689f10e9636c2651cdb503ca0c4c2fc85fb073a0e7c4ba882d10be35b44b888830a1e33aa3bec2ab194a328c3be880107420e7c6488943128224cc18a8069105a24fc69382cd0c4a0d8c6474c9190020e7c1d0831110c226c44d78d09105a26b45888d5490c30c44400839f074221844fb882d1992029c6484d4b830a0b3a430cd2d1a9d1df62c182ab0bf617e46a589431282) (ReplayFast.packedGroup 6 0x2b2684c0691a1139361bd83569c970dd41ab4e4984ee0a9a600c3a11801391e18a8b04964b20bc5924e458e9217e43fe4e4386ce1f8a720c1cf076a0c0271fc3a3180a1ffa71ec22b0e0138ee32e87e09c7315043db4e378f6e38d6330854c8a8f151c167465d8f6e19742a44e33859e19942a84e318a2a05443154e2f8d72063c3344e2d8292050c1ad4e2b99f6222c0c94e298ca2194c41d4e27831e0b3a712c7430ef5388e3d8854c8fab19243ea86449c431c8437f4e1f8836104c5134e1d89ee167a70dc72b0e5200ba70cc08305b9385e37184929c2b0e441c9802e9c271fcc3f88679023a2b82708cb910ba21fd43f88383070a134c0174e0f81ce167a706c0690a99382e29484909c13100c22d4e0782220d72702c35904920d7a701c1370c8938060d386789b5f144c6d788da9bff19a46fdc7b30595242e6f585c71636166c485859e896712cc20e4df3834e37c6395872905b60b7c6f4c119005d28960c48a249b6b0db46cfc7170fc534e632982ad0f6d117e327869d0e861a143a187fd09ca117c3ff8d39026a1a74327870b1096234433384e51acb0fd42234cc990aa332222fc7430d3a193c385877908be199a69cc26b156134261b382cc999b0cb456a4cc989ca32ae09a8a0c97b30bb413582ee94bb017415782cc945b15742af811d1529239e6458a5c91bb1b8400d848e918f19c433984d68b5734e46828d110b56231c4df861d1a12239c6668cab11b9231e41b89bf073e0e844638a2d11bb24642b489a2918f0d9c3f1870905563424189861d160a231c29486d90f4a1d0447387fc8b57341468883411a721f7446e883706ce0e741cb85ab199234645ec8972999316ac6828d11068234e43ee88dd106e0d9c1ce839712da2f665ec8dfb1ac92f662d58d391b3e2f622d5cd051a220d0469c87dd11ba20dc1ce8397199216ac4b98dfb124916ae69c85ab1992341468883411a721f7446e8837073a0e5c6f480211be636d26e8c165019d36d64b28917064a05941f780cf049e04641ca4cc99a720d9c1558d331991356e2fe8ac0945b2d5c2d78d5a91bb23741ce83971a0a34446e88db5106e28b26dacd390b570c4c1cf8d091b6a2d5c2d785c10b5537a66888d05106e14a41b38b570fc6168c384864d02ca00746ff4dd191ba34e46cfc367055634ca46ecd3906ce34146888d9f11ba32ac6b28569135e0c4c7014d65924a247c68cc3131a3132ae1888c55137123761ce8397106e23746e88569123123764d1861d0aca26fc463c3110cb60d9c3b98d0916ae1f8c5888a6b0e1213040c18d1d1aca004c36188c70ffa11ac1b38b570fc613046848cce918f1b0c0098cab0e3223f446388dd0a2e10826b2c999199e35945604d9f9a0a344441b8d3906ce0e741cb8df117b2367c7008d1897b334e46f4836706222f64701cd1913512f661558bd89be3341468888371a720e741cb8cc91ba238046f84a2d92e628b44924e0186060c4c1f58165124937466e889649bff20dc29486d9092219343d787a509fa36860ae8d99853a00fa664cd111a0a0c4469c8367055618745358cc9059a060c02d8dff1b420c444d7898f11ce1ff45ab8d99195637d26ffc6d915b137f621a8b669bf7059419283ef049e0e5408e81190c9a033c29480209bf3149c3264de182ca0c940674d9f92da28b448f4d8f8a6a162a69ccd051a7234426c4c2a30f55359e0b283ea9a7327044158de09a0b151449a4ccb8d6224ea2c2c16f032915162a28d110b0a34146658d8f1a720c1466c4d399ace34e26b6c18316b1359647285fd199d332e6828d651ada332c1b38b570fc617042e18cc910b623f462a87189adb332c69cc61d06ce2d5c6b68d9e9a0b2004682839d167e34e2665c305199516162a285851b11359e1b382ab06923764550812f1acd16166fc8585137d358638587788b0b0d9c155831316ae1f8c6e082cb1bb21c2438881850b0a35661a38d610ffd16163be82ab06ce214c2d588730b0a3562473cb5706ce1f8c26083130efa0e841cf8ccf0bfa356c4734df986ce27c41898d191a122d5c3f1877d1bef13046a7c85b1a9d33361cf83a11a1236d46ad85af199936262a289bd100236243fe874919920d9c5ab87e30efa1c446674df58b6616d46674df3862637c61b382ab1bdf0b3402d8da09bd3168c5ab4de582ca191a2a2c5451a2237946f489f29bdb11cc20184389bd7171c2ae4de98f7a1eec4ba8d0313d9379e323864d09e214b26f2c8351bc115162a289431a22378e4178de1997e17846f04ddf831e07a26ecc39f1b952a3e39d8a8e9ba3245c516c165064a0faa2a2cdd1137a15144df48f18b962e9a2a2c9c106260aac35f8d111bbe23c44dc818f1bb20b3c2a287b70ca2194c5164de1997e30641c68ba291e323c46884ddf8626377c68c83611346176c3fa4ddf91e2330c4d44ddd83da07a412f828e9bb7144c01388de945b0aac6648d27059e28b44294dd988361c3468b48f194e20e3c4784dd782ba0fb22d6c4150b5a1522235caa909ca11aa6eac4bf1a3d37466e88d109ba7169c4d54dd1905e27026e6c5651b99373e3e189749b9b171c6bb4dcb8e961ffa6e4cdc11b8a214c6e3c5bd0e221f826e2c5bf1b870dac3f2414f8a222ce467286290b7e053a6e0c3691b7f1c4c3f14dbd84821f8a6ddc1eb03d208e41474d119a22)))) (q (q (ReplayFast.packedGroup 6 0x13547f4c255005d3a8619c88331d413f9e252802f0b9a3f96070859a9f5704fc7d54fe38c9e20f27f0c28304f61c025c6c6b717193f7e08586489fbb039c1ae4f978dce3e5a7edc4c3099e1bfa7ecc30f128d3f5e41b8efe9fab06ec0df81929fa705943254fd1803615f2730c58d0b1204bc7304fcf8dce1eba7e6c3bd1f353f2e15183f09f93051402c4ce799ce1eb27e3c33d18753f1604b800e9f87057401f4fc18a5a190a7dfc45f12b13ef631b816318361eaa7ddc1cd041d3ee627d8aae9f6f12b425280e701de00bc518800e89c720043fe858904de138c5804e178dc614a42b88e710c860cec19c801d1c2e12442018af49f6b252415889469ec3261c4c1892f1ec226127d9c983031e24ba4a8c95112593ec62d08599022203c27d7c0290bdd3eb64c3870b13053eae02b80f09f531a8434e899a9717193c5c54fa797d6269c2d789c49f4b3e842d0859902223e8e26685ee9f4313b4261852e9f3f2bfc2d08599022213442f74f9d88b6123c24884cb08793e6e1dd803e9f33006c1094f97803608427cac281007d34165f587e088931ec422445ab857616aa2a2c1e10a8917ae3fc8d04809b0aec02645e78bce00ac2f545ab83c216aa2a2c7f90a893e4e3568b3a9a0b0aec6824c118e3e3042026c7f900993c1624d8f049f230aac6844dfd8e6637f263ac4ff18e932163618c8491e71a8c4794e4186463902259c3f709653ae63dc89c282ef08dc0bb4d2f84f234ba0bec17d1d7113be24784ef09253a6602b8e989f1f01dc02c4f8d86f61fd27c5c183081619fa7c4c4330ac13e1e1ce8c9a9f0b00240d08b9e9f0701741674f419b963d027c0c8f906ad3dfe34687009efb1ec42a54f7b801603c27bcc8f90e013dde034830705993dd62fc8ac09ee7020c19882de9ee3069c7b7c32b05b53db64198cd69ed705f40d64aad955a122a7b4c56d09153d9e2b6855c9ecb08b43804f63866215b40418c3a9ec31c2c5a14f5f903a2b0a7aec00902f62e7a5f7cbef0a913d6e15482ee9eb3194c0b586689eaf016c7aac36105b93d4e3a787ff04d63d226cfc3691b3d3d461968e189e9f16e43f04f4d898212ec3154f4b8306350a7a4c64f0d0d3d1e1b0818305b53d160bd81ac9e871c3c4294f418e961dfa79fc1df041129263848a489e7b15a45a54d859b0a0b3279dc5b50b66215262fc42d18bd3ce600480f09e6f1c245dc4f358b861f92799c5c1082a1522798c6770cfa07fc3794f2f9c76107a796c39716ed30f63a58c3c9e5706841704f298e9e1ffa571c40b15c53c9e3858f189e4b16bc6c54f23830607a226ec4dd09d21de2790c4ad0b312c1635b8a66959b0c5458280691599337629a8cdc9e3f03bc1ae4f1d80ee160278dc8db0a293c662d787e09e2f03bc2cf4f158b46152a6a5c2ad1a95200e1d1874b10053c4e20586769e23033c066805301493c3e3e180a49e1b020c2ae4f0b8cd61ecc1674f09892238242494f07806e225c0e14f058e5210ac37f84fd08113c0e1d68f01021a2862780c31d05b93bfe15287a69dab1b2c76a4efd87020d5a6d8ca0b1b613bee08d8af90016022277cc22d0e093bce16f82db02323bca77bc2db06ff0df41bf802e9deb0b7c16d86790cf604642698ef384ae00ba778c69b1ddf37cc33c4a318dee09545188bb09ddb08ac3b787009dd708ac1ab82830e01372e1308dca9dd31f843f2871106d6214a773c35906be0474124802e9dcb0ccc19a801c9dc70de4073811e9dc3135408e802e99eb14ec67a4edf856e1eda76ecedd0bc22e8c55c83830fe53b763fa87f1070a2ae276dca1f07261fd276cc5610cea0b8276bc5290aca190a58ec7151639141667286250c4e14140808a2e9dab1b4439f4ed38a5220dc3264ed18cbe37ea767c07d010a03ca70ece1d0b353b361548b7a9d9704640434ec9937623b44be4ec788fe2be2762c11d02220d6a5f0c7b70fc230241fc85bd0b722f82761c4d308713b062b680869d7f13142574ebd821e03c275dc2490e093ae6123822e9d6f091c1704eb582260fb2759c11702cd3ac618482a9059532ae26e8caa9d5f046c16e417182e20712512c41b08262892756c1b91a821a1a755c18d030e289a754c189055a0b3a753c32306013a9603486ba9d4715c47384ea18dca1f6a74fc76b1c793a6609f809e8f0f1e1c32446bb8d763a6274ec5ff10013a6e2d785488f430fac1f387a110713a660c78e270f66299a207c40f0ca219aa74bc4650f013a5627e88169d2716e43f24e918caa195c4214e8f8b323a3627f86fe8253049c09488009d1701a473f4e89855e1eda743c31f05bd0ad615a85390f6d145e26d85169d0b10345134e238832388c41e4e8387020b82740c5af0fc939fe29a85af0a9539f6288877e9cf70d841ac4e79911e065273bc4e50d0928de1158a369aeb062c6ba4e7582720292739c80115420792738c8330dc61f6a534c06914d139be6a48a0c9cdb0d842d187e49cd72aa42894e698ffa138c2c74e67874a0bb409988009ccb1c5468b8e63897a1f82730c04501b136fe1b68dbe9cbf0e9472ec09105d92fb65f687e0966b20b459a4e5b8bea20042c5839701a20d6245ac373109222d2572c82d15c939662e087e09caf06d410c4dd18aea37421e4c2df07920b8272ac6570f6d394e1e886469ca3212445a83709c9f18442cc40ad8032) (ReplayFast.packedGroup 6 0x1b8436c87c5226342a4897d0df138544b62c886ff09fe1dc2763c5531d8d44ae89182f30ce643142d18397225615642e883c91f561b2c36d912d225e430c4c6512f96ae2702896d0c312bd44ae33984d115f21b2437087c5225342a47d5512593122d5c4ad51239fea12ac7e6511f84920b8288ec1110b4212ac01f5119861a28fa884c00b095a4422578c82915e1444e688898ca2171734017510792f626cc2f5894ca20b0b8416d8321011143ee08d811d05c142e601d910a9fa7297c8434fab9a2225f21e8c3d107a6192a6f6c181001d313640e8af0902b208c7e9480d86420b7a179d0c51bda05242c890b905e643fc50542f3a18a37b42c890b902923eac8088c4d0ba215642e3859309a210e4241847d101a205430c83c7001e310427f870300b205f412282f305f643ac10490b2902b205457d480d829231344068c750c31203640688151b113eae57a800d21f537b686284d11bda441c23f848308fa44742e385d30ab217448088425224644947d59011220a444a7d5d1050f7a3eaa882c03b007244648828d289f5720e488f8283007e310425586ed0b420a7c1918fab01962efc75d83f0989b088c626803ea23f3f8488f5125a0221b8c36787c5224a1d743ad9127876e00fa892cc3f1a5244641da803ea233051488c5123a18a441c23e84d11bda0ef41dd911f22431db401f511f987e00fa88ecaff15ea002c884511b9042362288cc141222f01640075115931625d44f688ed1285441e268843f1b6610e42e985a10016441a889cfe1078d444652f82dca0bb0a0c82e510f94be3c02886c8331b11442e01e83c6a21344242d050d185464342884c111220f050407851058d1a1dc2881c37f05c144067908a45001d43fe27f803ea1fb052487dcc75007d43e60a4803e989f313c01f50efa1d243bc21b4db19b621bfa87bc5990b3636cc86790f588fe1572879c98d12be0aac16650cd93c627e44fb90cd13d543c64b6830f123d43be0168ff6a1db00fc27b8f16a1d7297c5a348e7863a239c16d40bb8176082285ec98913f242f44a04e5387a6394a874c4c5080a10da873c9fb13da29e44f950e5931627ec4a1854512b9438e4b38ec9126943864c4895b05560d2286fc97d0bd6253a86ec07900b13ece7d98948a1b725dc184895ea1b318c431987aa88ab100c22a50d786620b7286ac47d099614aa869c1af04b12c4e5898976a1a320b43d550cf80aa42ba866c45f13e1432e23e84cb087d43260ce8258844f089c0c050c787860f1401f50c59d1e3f8401f81491fc200fc0a0859aa1871ffc860c9bd217f1d0c4dd50bd8a8a256a85dc94513f2257c189894513de28fc4bb50b985061bfa85bc8370f5542ce85990b59a22262a859cd11131a260c4c2845f130d42c68548085033a00ba857c10d01e13a3627b8e8c95a70aac56941dd83021f040ee4e8f89563a3a856d007127142ae53d87f6a153297c853c31d05b5427e84f89a8a14b0f4c1e787aaa1470ccc81850a186f61fda84fc5b913a5427616d82e10662022284dc4c51df142662658436a12f12e4472509581ce04641ae5093805e129463b50918e021c8c60d8fdd86fe3f7202bc13f00ae0292847c02b005a0e52846c8371fa5422e34f8f48a1130e641cd8a0ca10f069c19582e29bf320dc6fc50858996134432650838e1619a2840c29920ff0ed41f7507d854a1b44108507b8a6a26d283cc423091a130c2045041805e297c820507783323eea574c52915d141b62b2906ca0eb0ae43db4ae38ef22b8c233507383460b8a06bc84f0029034e06980d6a0e309fc0ec506f95fe123238ec02711fe1c72836c6c91fd541ae49c86bf13ad29ce53987f5071e2a3a834c01f0411419e14c8208a0cb026c1805063895a1bfa830c3ad06b1417e296864ca0bb09d43d5505b8ed641663b4803ea0af223c42b5055895a3fda829c6bf1279414608d80888a2f11a428b846ca09f00bc21a855a973f2e7c044802903592de618b8b78a09b0934153504b8ad23fec2ae504983420b7a823c1a91de619f27f3c6091fcd09ce13982a6a0871354414904307da045c017904584960d5a821c4d504a200bc76282710e420a9a820c07f05b940fe2d7858ca07b166c2cc80e72077129401750398706305a81bc6bf0ef10d2e1a7834b056e0ae41b58369144d40d60cd867aa067177460d503183320b6a79dc829198537d66ec8f3b1bea40be3a485fd0ff937d61d08dc11bea217c7744f3b9bb237044008aa10bfe217c5068f3b1dd140b600e848aa05708a401f5029903a330a0ebc1d703961bca813c35d028203ca812c37906ee00ba76ec385070600ba415c82b1db9408e1168180a0431ffc5508b00a03f1d7401f501d80ee3d9a80dd01b12761ab44ef501b8d3e1ae449e501984863942508c5370a72284280bc69f0322299412182caa02b1b3c3af84510d31404e327869f0ccd40462e985cf005d403e08a8e18a01b094c0d8500b84aa0b82804c60f0c2200fa777c1a71ddd401e4b581bb13a94016323864b099a14b2801c25704aa0b8a800c07f1fff0cb416e4787943e1c023c2c7850f0d3bc60d38ef0984705246114ffd8aba15842b284389ff717642ee802e9ff3173c2cf4ff78e0a1bfc13e822e9feb204437f4ff384f608ba7f8c5d50bae3fbe70a8c189fdb20a45d44feb886635dc33b867b18c6)) (q (ReplayFast.packedGroup 6 0x46b423f84830dc210c43e08b55236e2024407859722d61c04007803f22fe09c401791bd17263ad402c8c7302be3c441818b5313813ad608c8eb496a70234639815f07da0d848dd89ab12ca2d4c49951bd80f229828dbca1d235a10c42cd91b7100e467e8b58ca9233d46ee74989b6a37326dc2dc89a2a36f2874179881723631dbc01f4b5596aa16628d6d0e922b3454401f515787d20fb419b8bbea237415c0c950f38a9a041c2a44db1856225ca37ac6f5228236c41318eb7894a42aa6d8c6f5228236c475b915722361fdc3f890f706c218cc2f886051bd6016c8ae8119094a36cc0178e150906093c129824922b21bb43c387411f2a082418187fd21e5456637a914122363adc87b87f10c6637ac8ae84a50c0a46c288dc6f5228210f457f802b005a167c88d80f09d6f1bd48a08db11d6e1bac8ac842f215545d6029800ea2b345048ac4eb78dea4504620917521ee1efc30c4e038b722752652c0f1205613fc2ce46f59d6e2fec37a8609228e166c23f847d1c051bd66d88eb722ae1a6c8d685f10c0a1bd4375847f007e2fec205915115fe00fc2ae8ca5236546d618087c4a3674544252916b0e02087c8b051518dfe09f438246f59d6e46b43028db117f645d48a886f508fe10bc8d8c03f235f1dac8b58701043e45842ae51ad9d6e2fec2cc90f715fd46ae1848315122146a64c19177942e25b28abcbfb0c0e451c2cc859b08fe11f457f8645026e43da75bcdb105e63adc8a8917722ae46a401d8039028e04f43b891ab235a20e43808249048a0fb28d6c039045e1c028d5cd290e0234bc75387c4a35336c475b915122ee455c6358c470c31469e8d2874312e231b44c351a5930a31b44b74ca58e821ff45adc9e7194a2d6a8d1c21f233a003a8cbc703007a08ba8abcdb11d6e4544375917708e611f461f91570c22465c8088591007e46863b78c98a32f36c475b91510dd611fc239847d187e45dc3089157085e15748cb919fa33600ba8cec1c90301466e8bf803ea33325b44aa83090599465e03d803f0ede46568b5800ea3131c2c809515795ea10f457f802b005a455a8bbcdb11d6e45448bb86eb1f3e10bc23f918922a5464e4f989ed13f6452c53c5191832e06028c7c3370195463601c877122c9454e2cc84ab0aba43dc8a9918b80721dc28bbcdb11d6e45443758f9f085e45dc8c4c5a30ab240448c381a314c1461e4e09185a302460e62e8b51130546064c38b5712b145fe3b7917d843e1c028bdc0eb001d45e63858e42a2ef166c2cc8eb722a236c4375847f1f3e10bc179855d21ee454c4fe8055026e1bf40078197100e06040fac1f903ea0fba8a8c6d5188245d46d98439228e1bfc7fc876b028600fa75bcdb108161bb48ba91510ab240443df86ed0d3645dc346870104923ada8a8cdb10dea1bb423f9175085e102c34d87bf22ee157403e80850d1a45428bbd0e51a22260c7d98fad0cd945d66208af5087a2bfc016870504c640ac7fb517183460b6a8adc96d08be25c28aac2dd03fe0b826d8c2f3081636c48ad84d115ea40445fd84391efe0a8c367915514be45c43c583e9063a1f128b8d1551a52003c875916f848e1c028adcdb10816456c13184a515fe36cc7bf847f0d9e45bc3c786fd22e645548b8855ca2e705747695171810a01f452f802f2192003a8b7d15b04c636cc367847f094a3dfc57f8db1081645942cd855d0c124554042807d22a1456e8ad8f7f0dce00ac01684c522ae451a8b1c3670699456e60f915b08fe458c21787010aba4574255916b22c245b610f803ea2d740ac3805169828e01628b3c2230e09459607080eb22a34544017516395fe1bfa8aacd1122a94586017915f80f6003a8aec599229a167a8adcdb30de21d5c37f5159887a2bfc015802d0b32455e2cf8c6f223700247fb4db18eb236c42688af5202210e423e911a9b631d641798a1d1b6211f441088170f5618446cc5155930624bc7d98da31309454e2cd89fd00aa4546694800e9f6b433c1704db18eb236c25c9cb931f69453e1ce8964a29b050c867514b93160e744ba4e75819e2adc73a80caa2930ac41ce8bab142e399c6d58aa106d6301451751479b6610e48a2c4d10b31450e0c7895ca283174457a513f853a1eaa5fdc5c715e90bce17990ff17f544f619782dca18b18142804bfb97f60bcc86284d1227644f433986c71a7a40443dc912aa27b43142688bfb22760bcc21e843920221b4c1d9912aa2771b5c371843897f70bcc87f8bfaa27309ec13a8258a267168408885eea1ff10143828fe114160d542d0814921fd448e4b6830912a943f6112870497f70bcc86284d12266404487e8bfb1efe448c365912aa247431489990fd09a22fec7bf82f308721b54895901096b7279c4fa8b5b13f53dfe36d86e708712fee5fd90c522664044179912308663dfc3795123a18a0bcc899901117f61bb47bfc2251efd2fee862913320220bcc891867306ee0a8c5fd50bb92ee257c15490baa247431487e82f309a210e43679122987f183c3b68c3ea26f089489ac7590e0144ce86282f315ea2be436490fd224544ae7f082250e021c142558770a2470eb43e24d5194720e0c6a850fd87660bce86284d105e619cc7f0912321fa44ac36f8d3d0b8e15641e48faaa1fb003487e9108a257431489985c7225544ce862912305e619cc2688af90d92) (q (ReplayFast.packedGroup 6 0x1f243f8443b81761eec36980bb0d8e46b421d86e3227636cc015802d09a216642cf826318de1864004803d0eb642ca30bc03d0c2d10ee36986c7235a10ec6d98439005600b426885990b3e098c6358c6f0c3200248cb50b3845e1c0a5fdd15d0ab910ee05d86e9235a1b4c36390b3017610ec5fd8559202245b63e891af04a60b728a9c45f13052fee21d842f08fe1574042802f00fa1b4c36391ad22a6003c6358d288da702ec21d86c717f6159c6f5916d0da6471a8b6c0bb0876159c6f586c717f645b437191c6a2db02ec21d85671bd61b1c5fd916d238f36cc8ae516d81761b1c8d6840b0d361ba48e387bd238a279c4fd89f5128a45b44af51c7887610bc05d85671bd60bcc042802f065e297c41a83e9049a0b6a8e2d1c3236e3d8221dc0bb0d8e10ec36986e315ea46b457f8b4ca387262c8ddc9ed13e6340c4ba51b78bd625644ab8d03128d46be3e882de8d8f02ec36f86d7235a1b1c8974ca592562cec4a346c78d8e10d405d8673065e297c16d4b4da2a23a3c5a646c781761b7436386d7235a2be465251ad8f7202ea7b0cf61129145b63858d16a1ab46e44e04e0393e616e44eb46f59c0627b209ec2e105b60cd404440bb8dea19cc05d813d0ba22be436486e10db245b42e58fab0ba213442d1840b21a945b637a8c4d027b45b437a813d01761b2457c85c70ab21b2c2688673235945b63df813d827a02ec26886f50ce645b436c86db15f215642e391ad94c23eaa8b6c13d017613442d186f522da2be43798559235945b626885a30ce6102c21986e1225e43564be90a914c2016c2a889b3135626b46818964827b0bcc05d86f5027a45b480891af0eb243528d9c159067d43564108d89102e13c486a51af81761bd409e916d0866156426886f30b4646b67e9918d938225f45ab894ea2db134433985ef0b4625f44e08b5721f6253a09ec0bb1d8e171c57c847308fa13442e6802f0c0e208c325815d22fe30fc01f40bb817604f485584c50d1a1bfa05dc6f5017604f43fb916d231a1b6c6528435215546363fb916d15ee1bca8b6c43114f545263d183eea26315a478643d985be0f64170512994be3dba877c9870bd62562834c98b130216e44bd501f828e04fc2ce41d7a34e1ff209ec1d70dea02ec09e86c50f89075e37a81d71d1e10d405d813d0ce60bcc8349129203e1c048b590ef0c32166a894ce8f106e407c380916b21de166c8948d8904920a8c31bc63707d944a61179161053a43642ae50ef995245b463f50698dea075c21a80bb027a1b6c33991290c6718242cd9165026e1e2c3c6864883af1bd409e86d921d243bc37f87050eb6098c815413d81761bd4339863303ae1b2462091ad086a04f4898868d0c3245ac834859aa2633104346916b20d2166c01f91af185e46cc31a811f005d43966368946a0d332a40178c2f007d3f7e875800e827b1bd405d863303ae1b2c62082f30d9246b421a8fdf10721a3401c916502793f7e304859b0d1a4592101c7a104060fb2617c21f052a096209ecc6107da04f42cd41d781761f1431980bb0dea19cc1798c2f0f861bcc6528323086a075c41c87a107d20a6414f802f16a6055c70e803e83af1bcc72791bb20d2003c0eb902b0301361e18f82da985f02ec37a86e1086219cc898463381761bd4179840b0d360d846178fdf0d921b2c6208633235a10d452f8d1121ca42f44bc892f130225244c6898712c2144475887e303161f946048d1f180630f42608d808c6731041b085830c3a46b429f843514be439485e8ca12292166c2f891b70aba18d43198569067e46346c383eea37f093c1ca514986c21f943f184c1172618742c180d1231a041c166895f129245244a351ada1d2098c8d651b797260d8402d8119072a09243808741236e1ff486d51b78ffa0b344af518d8fc61f9426088e50e2609044b88eb112b13296874843721de1bfc382915100560024652803b0ee13f7e61780bb0f8930be3e180bb0dea19cc1798fdf237e1bcc19191b7211e463461784ab0dfe47066358598a31b00ec01c918d0ee2166c3808147049234bc18051bf86c210cc370843114be441c68890e51d2626027efc0bb0dea19cc7ef86f3236e423c72791bb185f30bc834c323007e073c7208299013241a28ddce4f0c1246342cd51b794be3a1c262915c9fbf02ec37a86e10862297c8974e4f895618142cc4ded8be21ff44e14c2f985e40ac0074c2f8e023e546f640bb81761fc44048c2e9af30d34632c347025a036a617c0bb0fee1fc42cd8599021e13140178249100e1e1a599c77f047a1de2241c34d1af20d22102c0e1005d07d64be91b916ad02ee17980bb0c221bd43df80390ce6393c2cd84c5026e03ac8b2800f0dfa201c0c081f503b902ee37a82f3090610d421980bb0c0e166c1028a1d0a5a203c07888231fbd203e01f80e522fe00ba102c607103e2da205dc6f5090610cc21a8673143a30bc3df86f3040a00fc3b7917f23660a64380802f0aba319407280ba840b0bcc37a8483086630bc3e087bf0de6287405282050b36203c8ca4205a19e03c42ae810f021608142c040bb8b022ccc05d8058985f120c50e90d50dea19cc3ac916b0e0230bc2cd88090f560a8c14e822e985f1d648b58ca9233631fa5a9c10f185d081619b80c5040a0f9a241c4830c0e46dc37a44838dea19cc17987bf143a) (ReplayFast.packedGroup 6 0xc4c18b890e98f706e463d4c598e82316287cc9fd0b3542ee497830d12c12c4e33781ae83830b5433887291c36039c58981c11d8b40948304b1381ce0dfc87d820283830b5470d80e70e561ca487c87090cb607043708b1313ee2d7c7164b1381ce1c2434d8b131c5b40941014b138b4604742e9910b10722c4c85d839721da3b1413882a696271f844f6894312ba25d44f989b10e8606ec7c9877908921a2a0e0c0e70e1207044fb8b5f204a40f42cf86fb0956479c71687e9875e00fa0e0c0e70e1240940e082038b3e1bec1ae41c18de603d434d85a3022e174c88589a31072080c1cb83b1075e45044f789fb1342257c4bb90db13ea277401f87e914762c4c15482eb167213641b68133038206fc20851418fc227b44cf89f313b61d0c58a504586ee411287cc71f05a943b61f483ed02be0cfa7bcd0110b353a364cf8d51931e16e44ca4ac7a1da291228dc765053a0a1221dc7630f550e1628d87aa85ab02ec16a867d158e31bc6a89205087628e46758385005e12948a0443b84a644ac21d8cea9aa31b6c3c58f7898df35443f84ac7958e06a451c42d585aa47dc7468c6f1fc243e2637ce8d232e12b42c884a518de474a8fbc0bb05aa19f490291f72166482425284ab045a067c380903d005e1dc47f08ec4a3ef03bc8fc8a450b4244ac7f084a5095600bc8fb803ea41302ec903c00f240b12b420486ff09fa465a901cef9045a0604255870105021dc28ffd0110ac147ee2cd859901ce128401751f981de291470283590b424044885811d098e17ba881d10b23692f2e1bb8bcb220546d632484850c8d0b5616a89c28b2723e42c981aa85ab47ec71e86db017647fc33e81a103b647e40a4814718460b548da5201865a41028ffcc570e021d0454651fb9c7a47d436d80bb007e03b48fd867d035206842cd85a11fce404425284ad1dce17bc00791f7828a47da8fdd1f51c7a00fc33e80ed11f21c148fd84a5207a23e48fd802f23fb04741ae51fb84a60d728fcce3d23ea00fa8fbc11b00b138f63ae8e3ca217172488551f589561d6c37f4ded8b4640443f28627046237b27dac3af1f6947ce2e3855aa3df0db43f251ed8ab615840418580a3cb217c450828ea197129c01f4faf805a3eba78bcd89005d30460778a188b27094c1ad42f3807e03b42d040bb835e47b405d868d141506be0d782f31e2e134421e8c111472164c5158249103a1fca2c9c1af05e62bfc78b84d1087a164c60885a10bae002c86580f10076465c0d782f315fe3c5c268843d182228e4515824923c9432e0d782f315fe3c5c60890fd147130460d782f31e2e134421e800b087e11fc8658aff0b263e7c2d085cd182247bc07881371046192a608cf1709a206bc179843d0b263e7c2e68aff0b42002c21f847f219647bc078803b026e192c63491968d8f1f3c3e4900485e70bcc6268c1085e747b43638405001606bc2c98f1709a20bcc2d0811101e200bc2f78137182228ac124824510460fb2608d1ed0d8e10142c985a100163c5c08880f10076465c8f686c7080a164c2d0800b1e2e04440788137035e1344017867305e630445058a2b0f1e09241f651f1934e14444c751ef835e3c5c26882f323e247bc2f751f18b9a10ec01751ed9e2e134417991ed005e47be0738ee6a3db3c5c179843aa27724cc0dd8964835f06bc3dc913aa3d3068c16f513b8b263c5c89d85d323d202ec00584050b4203c401d9196a3d33c5c17991e8a27706bc36b86e31b66164c2d08f1709a244ec80882f3141628ac8a8875b0f1e092401f81370fad3dfe3ac8a0a835f3c5c17981af23e21bac21291ee887747b487e41af9e2e47c42e390110b260bcc0d78405084a168437882a3145631a41249156835f47c478b901109a20bcc05d843b1efe40941128bc3035e47aa8f8cf1705e610b48f7c0bb23d347a4808870523db165470251eb8546409412c51e9844a40428f3d02506b51f5e1f687d707cd37b609385048b27164c78b859114163a348a88741007e18446f651e598d21fca2c9cf1709a20bcc2c98ee70175478e4be8e43129d47863028609007d477e4b585b912c947761ba832f23b70d5c13883e89f6b0a741f64ebd9d7a3ed28ecc30d12c93c5e78b840522b1475e14c83e703f20a128eac94d031e24ca8e8c1cf0509473e0c78940a2d313c427f87aaa2b3098c7479158a2870a648e64f17a28602ec1798bc3239e02ec1798f1698df31bc2cb8b5d06be0894115802f0232003c8b490ec9e2f474478b51d3a32e47462cb8358a287473c05d82f318de13148a18c6f98de167a8a1c5972285473e05d903d044a0bcc1ab80bb06ee40f28e6c1c90509472e3b28821227d47261ac914386be09241bc802e9e2f3c5c0074227844e075401f51038442060284dd1431285312641b8c489c07380c4d64bc7844200ba21dc0bb05e610ec84d84d10ab240441bf8bc72205471e1ba8f50a13710ec05d909b08fe155c8e38db32281471e33984352205426e21d855d00fa003c05d843b05e61574042909b06fe1b4e60b802e887702ec17986d315ea10ec57c40c385c2030c16d51af9ea628ba113c227007d46b63ac9092a32f1bfc8a887708da702ec17986d322833c5c859cef9001d31be1a98704887719cc218837f08751b4e2628aff06fe19cc21dc35706b2440c11289fc817702ec363843b2282))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c91a81e499e71ffc7368d11216a25244c088f3181217ec6794e6d8ffe1d0491285f1215e168c808823113822a8422e8e630fca26dc2fd8a0d10be48a442a4c0da04a30343a0913f0ffd303681285f11cda303481e82a3044a34a48694c0da04a3032857c59b1e4237cc2b09165215d44fe1cb92209cdb17c41bf8c0d148a487481e4c0da022089491e87029613171c41b8ed680c302343788061181a277c57b89ed135611743b98b0913aa1bd452a8f4f0ffa200469687150e2e09bc9044b09906e39b489f87090f2e1e0c40087e31f7a2c2289fc8370a5239b430486050ffa00fc3a0913e981b2bdc606523f89b61a1291ec59506b9236631386250252217c46c8515083612ec333523b894a149426b522b9c2a1fda606c08d137224d49158061011a1bc422e87730d3630344d889a72473398c52a88f3244a2b0490452379582333c40052359b8a333a744c98106d6333a5eed02517b9303603087fd0e823034744523380aa0b82744c69b011a1bc422e806124561ff43a689c110020e5c73188f31d1246ec4a9922724632604916cccf1b87170c6e1522b811a1bc42948e3100c2117434d92252456182430287fd1582200491687411362398c4798837245e03d4667885512f6283407383a51d8a2592917cc1b1e2d48b63fe8ac110021d041cb803f106e0a747de83ed13823a2452f894ea457023437885291c6201843fe8741243d489e1bf922186b20d5c0738c1c80c32bdc0304d4184621c6a030c061137509866a087ff04c209ac0f34e6d8a5238c441b921f0e821e3c3ad875d0ffe00fc1cb815d07da39b43244e318e4602ec8d34061a42e0234378845d0ee61a6c03089331286488449c85f90bf616e47318f4f1ea61c5c506885f2456215446c8e3080c3489c90b808d00c21bc2915c5f90bf616e442f8d810fca48a646c81010a2a18aa030c773138223cc731869b244a117403089a70bf217ec506885f10aa23642df8515241f1f94080862a80c323cc34d845d136e489432785f90bf601849078862a44f023437892172443193c5a09220a44b06e43a78f48a447130433352218a52469c34d861d0b0648343ff87410be2487e29488371e061c946c44f03805e058c88146d394be0eb478186d2a43b0894694921b9456003a8d3c723094a172426b4e638e2a398c8094e898c9e443c479818f1e6a19ac42a885310ae104c46691a719f63a24421520d8c9e3d4c3fd8135241a1a1290cd10b2079485e04689b8a42b28e481e5211894a135a79ac36f1e69483e46791a6a41b13940f25209804e215446f8a0d0a2a04a431451f38aca47ca5a0c69b08162d040d751c3848e3daa8ddcf4f0b7229546ae90190fc901862fd8060a34f00140db84470d11443e20d87150ccd0ff627283fd088d43e641b8ae982ca2ba285dc5610ada2c6a679c74d19e5411e49d8b3b12d93ade01690469cd7149c0174df380fa158216acdf31cd50236589808d0e4e19f416a90bb033606947fb8a391d6d42ee589808d0e4e19f416a8de31f563e4e1c58e6b835228e46754df384a61c9c0d08e15094a3fda16ac08d0e4e0b52046c08d138537c62e185c110a5023604689be98b312b49028f21140f16840888e1a83e70cac51041c18ada281a046c1f3011a2c4c0e0831f1443069c6f9867c838348340f9808d0382316451086f294df02640074a2188ba27045898a210e8229bc902867d0dfe06a40d084a5005e003c03c910e96c31fec8614a6f8ce21ca48544a2196261a6c3ff87fd073e0e842f889bd14421c24902867d035206847fb84a5241200ba510c7e10ef2137425c861f144239aa046c1f303823164589869b16c21174370808d14dd35663388df0811b46ec7c991a709d21fec04689710e8625ba046c741056236ac04687091c361cac3f080f523fe35643a1874b127a26ac18685c11cce28ba6acc93f223227a2046c2b1240a19f438086ff1ab206a40d08215094a0d841a7800f005e034403c805905ba02341818cd29f27285c3ff87fd125a25c44b7839f1ad236e47c987e30fc21de426e836b0972333a7c9c96f12e21c2438892050cfa06a40d08ff7001e1294020802f01ea215c6648843196719543424a6f930a261c497896121761d0c7c987b314dd2d860f981c118b22c4c37991c3034e348433e87290e121f842d18cb316c2469a659c7fd16c317c487c8fd283e7070462c81f30dc2437a537c985125e25843a18f93037630f473387fd0caa1a2c2728a6e83e7070462c897d16c207cc4e04b618ffe32cc1558d5283e72c4c0e08c590de648444be839716c21ff46a983231c8629243848315240a19f40cd81f3001e0c0404c891896c317c45b0894f1c862d5c38485a3241d484e08885a09493390c5248a6a96c33c845b09204a423316437981c1162648345c98cb322960e744b8896f128e1d0c7218b570ffa1c242d185f1240a483e33e85990b36066c0d284a5001e03940174cb38ffe354c6b18cb2a41b07044be520b93fa15826d3cf792022369a644c94d0612259262cc9c31626316438f867d03821f140d481a119114826654800f0b3601e408e805905f20b72644c71f1fee129401784ad001e039403c805905f232228ffc08523fd474e072859a9bef041c6fb4c5983821c7c36d8b1312fa24d462c91d2a3ef0d9c1558346a3a71ffc2d5894ea283) (ReplayFast.packedGroup 6 0x18cc05d8acf0be2018437381e10ee61a6c81d8d6313da267c4d8898b0c9e2c1487a824102d60aec6b7c2ab031223ec3db8cfb098223dc38d416b9362267c4f6864f160a43d4120841913161dcc2c190d313b617e42fd816b195a43cc678416b8f6a14e4715816b02da3d243fd874f069e0d1c42c80fb1add434e4d8899f13da193c58282410ee6160c30e90d3243600bc26080f519e140ee8088f790b3212949054d63959e18cc82a85f100c21b9c0f0869b22aa474c8be85a320d240ec0078b290242358c2fc8dc50b7216f44d5894d1ea6217c906cdb510a5358e2c189d524920aac9068d62a2fb1f943f0824322f9474e82a80bb0be2434c885802f23a617c4925800ea2ab18cc56785f100c24554926903b8b361664072903aa49b41542f8800f1652166c2cc8141026e129452f8868a4973f94594d1f5165200fa924c9d5132a269c007864f1cc610640b4883d14ce1c5c0c98e2b112248e6879885a98d325e44bd9069130a2e6c63487e4a2ab0184567863320aa17c42d192390fca0d848aa84a5005e07fe08d81ff21f545562d0805522a907fe0ff82dca0ab003482a52398b461f940308361001e066487d91fd83324272634c71512f225ec20c8551020a4062594c75d22d51e3641b8a828c6702344dc863313811e2e2568409165231da319c08d0be22b3c3c68633017601843738c690b3647b43c580550ac11e2e2cd8f21054200a401680bb01e2003c8b28141026e48f43c583ef066e3b2c2b04c69811a17c4567878d0c6608c4030869b0b4631a48bec7e50fc21c548d385f90bf645f45ab836b235e255a8d3c98116ae254a8bec94924722612634c5a303462cbc5a385a3011a18cc1508b2f234e12b48848c6922ae1682319c02d0b8e29fc7908633219e3ff23c6cacf0be21e344e080611f5e3c848fe800f0b3603ac60f917d189d47f615082231a5248f43a083610fca41a450b91df039646428d3cb2f247a003a3c6d1a70be21e342cd8e4f01d647f401f478d8be23c8441b800f1a5247d43c6875d1f86192291ec197044609628fecc1f22f9469e1188acf00c21b9c0f087730d36168c8fe923d11f727b44cf89b112ba193c20c8b050a92062429c8537108633ec5f788fb109a154438d8069234d48f62c182a10c760a842d188370fca0d8430e869b07da0fc41cb81ff06462a8461783c7024226ec7a981e48c77057431d8c1f216d48a619b816507e148762568902a3fb160c34d806103c21b9c56782310c3a0aec90d81a305422cbc12c821f23ea47f290dc9ed133e26c44c5864f08322c142a487b51c5605ac0b68f490ff613a43a7834f025e07928fec03f23d720dc0ae8a82959f17c404680610dce2b3c384872511ce47ac87a89e4a3d71c243f085a3207943d64f6899f1fc626c2567c5f1011a018492391eb13ca2b3c473923d21e92b3e04691eb13ca01842f892470176486c84f87e506c243d481e8acf23fa3c7c2f7800f1df3129477c50f5805a089487a521b93ca434c90c9247044a43d42d1859b1c9e03b490e51eb8be2491c030921b11ce089491489ed23d648f62d1859b0b3203b4255921ca3d700b487ac7e506c243d48f552298be2239c11292290be2239c1129247001e0ddc78f5239981246ba90dc0610be248e490d903d0be2491c91e8acf845a08ac9248acf0bdd492608d80e70b4212ac0078fc9a3f23f2401f523da3fa48f42f751fd81ce47f2923c4ad23ea38f417952458056424a567c4a5159e003a921ceaf005d49067ee923d894a1c127eecfdd005d486e7d782a11e420894016921aa47302ec2f880612432434c11282a11456486a914c1971a5206043a081b32115487671e803ea437409489f51a7802a12ec236513f84b243d678f8197001d434e29391a6a0c70df4150822503460962101c37f04052c9e6499063001d237e812913f1001018603089be8a2b009c42a88df141a145459350c983b60c02736c3af1c5b0ec401f4d419df22c26077800e91cf404481e406180c2485a3d0c223219101860308a8b011a1bc40308cf30f421c943c98795183640444738ab71a22350458489849a8302343788ab71a224044384864f16122524717892e9613039c7164ab7a02247fc04290f491cf159432681131bd51e86584808d0de201846798e6d11ce1e846888d4113091e864f689d5017607043fe874114aa20041cb9227130a46946ae831d14be168c3d08c8b190242ba473c69b011a1dcc378806119e62c2405d8e6d11ce250c49c8ab71a2224bc6a0c801072e350255bc45d14aa398c7a98ac1241208c48ff802e91cf1a6c04687730de201846798b091cda239c688877319e611744008397156e350491c90b49a8333cc4794ab7930223ce812922091cf117452f869b244a2b044008397244e23cc4ed898b229636a418e88e711c61e846458183029a00bc5328ce11a8123ce4008ac11cc623cc55b88f31cc62b0452a9208956f0e5c913898118da333c4b580f5063a239c0178ab7048e067490d4bdb8b4640443f2822517b539b605d808d23e61bc2584c08d0de201846798b09137533ce39184a50a4a10bc2e784d6961301842f88b090e4a40447bc89fd0c9e2d042b04b09961224d2606c2e70f6d2c2605d864f011a1bc403085f116121dcc34d8583244a303467987fb0d0a2cec4e088f31cc6139409a8037117a)) (q (ReplayFast.packedGroup 6 0x1c2c4f7864f0656420c0c187e306c20b6a15bc61d00c2383c4fa808d13ce27ec38589ef0c9e1a6c2c18b5b153e38e470789fb011a279c4f7806113ea2a7c34d8b5b0c3a1c2c327858305761f8c3f0823f021212f415b88e49c73257c0c887e30fc20dbc15f84bd1c72239215bc7e30fc208fc2e18e51056e214a786d171005d3be622f89d69c1f485c70789ba88fb191423e91f2839307248334e898ffe1edc13581731e0d383e0308c109c0b16f43f04ded93d2277c4f689ab0dea2d426b7c113022a0b72692c7092255341e2e485230c8533e64d6845f136130464de845f13812f6e024806e964f0a8c3d04add8ada3c320dbc1b71b722acc2738446958f33ec83a883a80c301844e148fd948a23f47909025001e0ae63918ef8856f104c2a087b705720adc41d48fd948a3c84007822d17860d740a080e718362ca247dc1491a4923de13d83588f0712743c184d691c70a743ae8fbc8f071e0c28048df854a38c489f878d23d62abc0b18499005d1e7e2e88adc8f1740941d783ec8e37341c3db44df8012022224cc32b03460822030caf700c110064be82ab129d0d564c082ab12a50d4e42588d107f9080e78f800e82d71c5c334823f0fc501860b5808d00c21b9c34d820313d6278c4ce89f706a627641aa89890c9e2b044008b1d22f90d561a9840102d60184373808d0ffa20043a0839706aa03bc8fc8e050c2e404456384df028e3e3c2c0855a86ab324c593800f0e4a306c25690111c1d0d4e030820302d60d544c487fd100231b43a08397093225ca101c08d13720d4c101840102d60184373871b0f1626ec3278b4123da270456088011cc6237c8be897c8f171ff4400826f0f3e1ff4400826f15821e2c4e048df930223dc4a9479f93da37b44ea478ba02208c42d18e631bda3a243f2471b86a605ac40083970ffa1d0420080610f161c6c24c914a8f170e5c24c91a48e3738c440083970ffa1d043278ac11682141424c871b11ee25f238dd0e5129114162e3855b0ac2021460d802f215e0a8486c435386aa10040b580610d3614144f6864f16821c6c3fe88010e820e5c649800f01de381480883528e3712b43c580e70ba6167a282c355080205ac04680610dce1ff44008741072e2f6c26f83538dce0a941a9855b0b020cdc81283e7018215821a9c723094a3fe426b870306a61e7c8ab4355880205ac04680610dce171c26f8e3106a9137e0d78db31c1e306a101c16b00c21b9c4cf820309be252c4bc8999158223da26fc6e712f226646cf8ac110020e5c89f89951b8a48d42de8d5c84070184373899f133210040b587730406252c26f89951cc636d4604899515821ff43a7920889bf1b9c4cc864f1c622d042e383558ffa20043a083970ab60a9441b902507da18fc0b1922e84071b9c715901104061c8c71880bb23d9080e80892271fba00bc1aa91ff040606ba200c16b011a0184373869b0b06137c4f589e3133a27dc4d78ac10a0a10044ad449986460a943738e31106e0fbc1f4816302ba0594017922f003e094c2908209039e00fa200c4190c9e299c8878db51e6a0624429885711a633ec24c87b7055e210c22184008a0b27dc4d78505135e193c4c4869b1582443c6cf8801072e48d489f89d88a0b1a6c373899d0c9e106433387090ffa20043a0839718222c9a26fc16b011a018437381e10ee61a6c28284df0e3626e426f864f11be267c4d890f51316257458282411add237e46f8ac111c625ec4a688f785560d9c7318b571b3e20046d48ccf1136041c07e82d10312120a471c64f158210645828e63107a200438b88e3245a252246fc979131e252c7318d9f1e6a48da26fc99913be26ac4f689571b6a3cd43fe880104de236442989010ea2139c26f8b8c91b32c743d88f328e3726e437381e10ee61a6c32788d9133e26c487a895d08322c140c8818911f6130438d88f711fa33ec91c48d98c9e1b9c3b9869b11be3d4c56088d91346398c3278419160a20f412088e32376254a46cc8d9131d237e71888de91c73cd40c4885319f61edc161c2c30a9914160b5808d00c21b9c3b9903b0a0a27b44f2899f136243d44c5864f15822c141208801072e36a489f88e313b633e438d4505a07605ac04680610dce45548318999135626146cf87fd10020e5c13783a1227e1bd44ea85050fc9455615d86e7132e26a44008397227e274c67c91baa27f38c48695063a0760aec0b59063158244fc731880122aa269c4bd917d9b3e48d28aac8011cc6193c41e8717237648c289fc16b227e0182831c64f057605ac03086e70d36418c89fce3110020e5c869c2a5065620dc52f83e89c63149c7185063931e265488791baa0770184715816b0ffa20043a08397248a489a746c3751edd236674688d913293f8e2de87150fc105ae0b589be8f2b1e543928d6318352c662a8854900d62c62715c72520c53506112913e959f35042d0463386fa45c228bc84f11b6005428b416b8be20184373808d0c661c243c987950e4a306c0b58e2b13ca26a46b18f4f13a505ae319872318361c943ca87930e122b3c2f8808d00c21b9c0f0869b02d638ae8088f790b3231a60868db30ac105ae07a85f1087e358c0b590f50fc2390c834416b82d631a43f187e106d23a3471589d51fc6269a715c5f90bf616e42de91af1355358e88586490216166a319c08d1372) (q (ReplayFast.packedGroup 6 0x2ab43988d1b1dd91cc63988c0e9ddb07fc55680610eb21c7c77692470e0247d4116803f18df0f148fc800e981f20646374aad80c242bc30381ff0db2184430790cd0eb21c7c6078aad0e0245ac6c491cb045d42be03090af219a2da26ebc2531bad43b62cd8649026e00fa872c361007e0fb48d983e8a1af06a480891eca19b208403050af83fe2c4c7a28060a10325ec89d8c9b12c941d68719067926a40ee18689669e8b1d6438f8f449feb25342dc89529e8b3f846cbc7011a8305f433e4d1ba01238f460d80e7146d1e4e25585052426287228dc4ab2075141660d91f483ff01843ac81ff0a0a1e4c3cb87210a36306a68cc3b311e52d5630385cd157f058c324451b80c21e8c3848abf0c1e146c01f83bb0f822d541b08c218fc627025aac3e907da43b408581f90b3e1bec1424b19866e0fba28dc117023a146a55fc7a3102e0eec88e8a1d007d0f0e1e18c93001d172e87b8a968a0b1414030875910421e8c2e580bb181e2afc50e8a970c0e2c6401f91cb090a156a594c3671a312c6603088210eb21bc455682a50f552a5e54b859a957f01844108c0f0eb2171c2e9922f155a147c57d8ab78f463e6c40b4a97a19e15822e5c0610eb2172c3738821054a1eac6078a97155b2ab4307852a955b1d6440b8ff523ea308254bc7591042181c54b8a259f9a205a46fc4ad22b1172e0ff80610de2141457b85cb10421d643d18b290e023fcc1178817239617c430385031382435431291a68b971d6441087a31b12147c8cd450580c21d641d985050dfe46b425283792441141689b806083ff01840ff850518361c942e980850f2a2adc2ae8db30de2167c2cc810f0c0e081c2c0450580c207fc3ac80bb0b961e5441087a3235a0cac3ca802d1c56068c1c3850515060b8c04181668f2b00a48ff45cb817607fc03087590de233cc8f981c109b600a441087a314be0a8c6c481670a3e146e7cd83ec89b72adc01741ff80c207fc38487930f2e306c39287230712136c1958a8302260b7226dc5cb0eb21e8c26d879511be3d147b58707095600fc1dd851a91bf29840868eb51026166a3cac3890b46045c1f883ed163e0c0c1cb87e12229172e1d99226840f01fc86b41ff840e01843ac81ff10421e8c59485cb0dce0a943d587950056287429547a3877a184440b45cb80c202ec0ff86f12476172c46f802920aa06b48de800e8b9702ec0ff86f12476297c03088210eb248bc3d1851f144a00bc52f87590e0245fc12385cb01122982512c32d07e20fa40ac8f9a91bf0ecc91384a516a91e568d687591a52068c8fa87010dfe45fc12484ad001e172e919803f0c22166a0ffc06103fe136e40c8be083ff081c03085cb0de2136c08e81fe8b971b9c10380611f5e1d6426d811b023a1c047b582e089b73ebc8d6420780c21d64303881f1c62205c3ca91f51fc21c041d98a5f243e05f437882db040e237a20dc0811ecd097e3a38f4904be1dea1fac70d07ea214a030c06113850fd675482cf19f619942a643538e8e1dd46cb8a0c856f1c3458c4259a2ba1582030d21700c226fa046c64f011908e650f85d7146a1fd2046ca65144a199a030c9bb0d36023403086ed0dd6117415b8abf04b21c240f08a1f01ea08e4840874306a6299480987791b3623bc0c88509004e0fd4468844686a71d0c53290130ef223bc0c884b706a508e6327869b12b2354c6f189530cd21dec68d8ab104723d6488d435389b6376a12cc0bb155a2afc15b808d00c21bac22e86ed03c209644ab83531a8242aa1a9c921062a168c2e88a390b9626ac11889d500d22c1c75485511a9233ec20d884f10a600640a880b084b302ec04680610dd609641a98d41894a41d49084353856e42ac12cc64f155a2afc15b808d00c21bac22e86ed03c21a6c2d185d10baa28e42e5823114f60a7c12c8743156223bc4d18d410ffa13941a989b7123225f42fd8069062a37646938d3a9a8308945158d409d133e8429784f30dfd0d4e2728953129217ec6ec8a1706a63a226a0c29f1a8132f63da8b3c84b325644d68a3b04b130de1128f1e84b3256449189ad062a01a458387b50e3615440c18a2504b22c44112898697a3175476e87f2977709e40bf81de955b26ec840808d00c21bb437582b7066e006c55f869b155a121423f8ab103662eec3848bd114f617549084bd18e862ac40d98bd10fed2eee3a18bbb14c92f4619b8a390e5e0a7c91e820917a228ac0078f1f12fa285c8618967072e02641804aad811a018437582b7197a420404680610dda1bac00d8aad0e1230da556caad0fee0ada556d081011a018437686eb056e419c19b801b157e175451c872f053e2ac455681b31f4214bc10484f317a21c0a840c061137932f653d8cbd0baa129405d84d720eb14648cb5067866e006c2e5882f02ca15cc8da86050c123c44840803ea0c715b42ad4ff1810237aa61bc7430d361de42818aad8d36193c3a18b4115592afe15b808d00c21bb47f8832b157e0664573838b0fee1cb450f872f186e01e48ae84ad001d30de0738c371fb93fc6195838b22e228e271cc6fb0301383e3fb90d700fe287a5f0cff115852d6e0d1802e856f023403086eb08ba1bb434d90cd1c1e27bc4f389f513f6193c38582b713ba38e44af8a2303222f845ad503b9206239a5f0c7e3057e2f827c7c5b916a138e64fa89e713f6) (ReplayFast.packedGroup 6 0x26e27d2c9b908be26f273ac92106163b22476c9bb01721ee44e188ed1381313604183350ade39d2476c8ed189a25f26b1c32f14be2e9a626c0b90dca1ef43758c3190621b8c3728021067605942ba80cd0c963c440a291488dd724d44b386eb12312e9e16d818314cd2d3e0bd800e91db02e4476897d0dc62644372864f136e1a6c58e8dc51b3e300449a864f244a2d3c2228a2e969f1a143a68a2e91db02e436b89b88dd70e74298c30b11d9136e8a7897a83e717445d341af8a4e297a05ec30512b502e60d78061189a06bc589806101723c8450e859b0b32129405e876f007e03ac07090ea817b07fc05e86f300c202e42cc84a50b36287479084db13ee06bc58990e50ce2386c37580e101ca26bc01f83bb102e208c4ec8ebd0b7243d205ec06101721664252859b143a3c840d78b13017a1dbc01f80e103f200ba05ec4a521ca386c37d80e101ca00fc00783bb228502e626d89f7035e2c4c4c481ff00c202e43b6876f007e07cc3798941017a208c3e08aad12e6358c33e895b03060c1453540bd931227dc3b6876f007e0ef44a080bd0b463e947d78b4f1c92116c2988159224a0cb440383ee817b4044690818304a609340d4895b14d60c0c18883e702b2249205cc1af1626136c0ff8061147a172c0f986f318623ffc01f8c61077a1e8c4118fa50bde2d3c08e81170222116c1f3814b0a6202e405e848a9fff172c51e85a30776205c4118fa50bde2d3c08e811b08b614c47ff90f5a24a27da618c4ab186244ca0f9c4db035e2c4c2d189f703e64492875c00f005e067c69041af80c23e6c0d750e5a2ca467a866c1a90cf942ee0d38e86a05b174454b4ff58076002c25380f10b413f96675859b04a6043c01744db89b601847cdc81d17513cc625e92229baf25543278956988f068c6c34a2589fa13e4204800e89b7018426d81af03fe28946188b13188e1dbc01f8aad0cfa413440388111bae2bb2556ce1b0dee17345564d638cfa05f40d48705094a3c0a623c06109b606bc0ff8a250de630c45898c47162600e46cb872b15d9311e6238e1b0e5617342cd810b1046440a623c67d0dfe1c0425284ad048e467c61fd10b0b3530c63b684ab08fa442c2cc4b498eda311a576d10b1fce1662556c0e10b39289603084db035e2c4c0fc86e1221607fc7278599094a14b401788231ac514c62be902c89b7270426d81af144a1b8429880610ede1db458981ff0f82201c408803f155a19f40be904d14561c142528b49034206a4007802f01d601e42cd8059023a2bb25a4cca1169241a45248ff4969f3c847d78a0689b7270403081af162614c43b6876f144a1b840ff803f0f82201c4088aad0cfa05f438284a5209a2d3c0d484da969f2d242d18d772176166a5a4d0e50fc928960d7853113822c4c030876d0ede07fc3798459120e00fc556867d0336003c075859b0b462892556c7091c361bdc3f080e10b461672512c061077a2c4c0ff86f303f21f943f083610e123cc433e819b03fa3fdc1f384a51861281e2568f21140e4152375c5cb0dd62a5a298c9c100c206bc3e08531144a1b845568b131692168c83485990b363c842528b4f0072433c8cf87090ce2390c5308ff4969f365c70d80e1007d2d263f087e50e120d8437f87011b2e19f425284ad043e08a401c88f9233e00bc007807905ba016419680a2955b00ec01e84ab0dfe386c88e8a1c944b06bc03081ff144a3f340d78b130a622ab401c8d970e122d7c7f28e1a955b2c4c0ff86f300c2289422c8907007e2ab42cc859b094a467c70d86fb0216043c8eb4aad8de60a645898a3d0bde045c088811d23ae0f9c2d086fb1e61289601e84ab08fa1c1c37f822f0e520034484c53308ae30fa298c1af162614c448485cb152d242658986eb8b9635dc2cd848508f21baa2e5c5d32022386c8b78d208a63172c0d781ff16261bcc2988459121207e480849098b362a5c375c0e11c36242490891648b9706bc589803b152e404423ec4ab120507e60d28d20835f270403081ff0dd606bc0fc86ed08fa1db42e5876f007e057488191b5053e168c5a745cb8506346a23ec061035e205c23e87a31f3511f603081ff03f228742e490ae83f327040ff8b4900c207fc2e58a250ede00fc09088110e8206bc376847d0b463c842cd859901d6038409b84a50dfa003c017829f232207e41f7447d83c21a6c3f2836108fa2ab48c08c5d219911f6195847d07d143364c1898713023eb412f8a9f0ef61de411f828d0a122eba512c06103fe172c0d78a248b9700ec2e585cf0eda42be2558c5a835f018441181ae9ed304ec0a280cc835f06bc4e04eed865644420d7c1ff035e2d22759c32b05b92d264de89b921aa2d42556c9e918ba261251ec4a5147911f60fe82da835f07fc37581af0b8e29fc2b28aad026e11f2556c5c70b9506be4e0806103fe1bb43758aad1f9a06ba0fdc29f07cd06be40381af03f63c842cd8263026e03ac07084a5001e00bc8b2822323220a7c12b81f907cd07ee2d190110b9e240c2568b490fca0d8414f8039247a1c04007817d21d646120d7c5cb0b46404448184ad08b607ec5a481ae83f7173c2979011053e168c3f283612336092c01f91d7050a3acc0fd8f689a370ef401f4aad83fe01843b684ab155a316c607c4d50b312ab625580610eda1bfa398c7650776205a0ffc1ff00c2)))) (q (q (ReplayFast.packedGroup 6 0x297c7188be6a353306c85b51a78aea3c42772c6e3106215c429487db1dca3c2264fcc9f137d466e1958eeea3231b84777518f856225aa64fc97d0f7a04f43dc85f1193e270a8c6c5f109b62002597c7b7165e3e7a8c5c837053a1c7c3ae87a6a30b07d44df514986721ba43ed41f592fa45240fa86070be2270c3de8c9ea2fb15c42948ea122df007478441b1867206c47504be590660ce41528c450c3205245f2516382fa1c025cec7ad173a1e9a0fac9bb229217c40fa91598f72270c8aacb3f1379454e19d85771ce107d657b81f51381023651d808ca29f133c297514b853e06947cc5149827a26fa035c06b0b76152a8a1ccad226e2154685913f80d6152a89bc70f03222992774cdc11dd1410e00d9042901f03ac4074b798d862de23f7c7ef17ad40061c49000a07f14d481f43f58e1e0fd20d8c83703613f260778fc8a08715b48c74b4980524862407cb49101d16ae3fc85aa84bf1a7412f4c3198622c0a7dec3af23b51fbe3f790429f6f1bec7db46398c723ef270bc8331c2d28c61168a30a24b1a7c7a94545857615120dec6570379238e31c88e2955b182455647938c1e1e4a88ec3af23b944263519224a1071ac48414ff18ad23fc25aac82316a9106e2e9841a87871dbc1e14499853e1262868c73921a143d61559162a1d744247904d4b8626352a398c8210e6141562e8855aa01b0c745734efb8ab23bea75fc4051d7d3b8612b8ee09f330cdc7cc41bd8e8e06f43434fc78e8a28327d4c71f23e93e9602284829f1f1c9c33b8327864e19e216ac72705aa19e209ecfed02793be677c86af0d4e24fa77cc99b0d5224c261fcef5034e0506109820f0532077a09ec13d01723be41978141106a2c0c3ed8571187e297c2e4859921d2132433b4c3f85b60b740d48089187d05063dc8141137626f44e18cd90e863dae50b897c9b0f069c6c34ef583423bd20a0c0b9027a3be4197814111da2b142f784d10ced3be63de9055138202e45818b93134625f44b3894f12320d9c7bb4ea58aee3f1a73ac8331d420a9423d87ae97d315d45f44d0986663bba66bc575066a1f6a32cc71f0cee19e4874865897d30cf43ed450580ea0b72193d0e904ff45447b5413d938209fc09e80b9064e277c4c18be90f7a265c4f086a70a092fa64f088350ae21ee43ed89e7065e0ce48754327864e26ea581c8350aea335a193c7bd04fe0c9c7d489bd0a0b1ee45814327827a20d413f80b90ae21f6c19783390f72447213fc13d106209fc18189a3064e385c197833906762e4c282898312aa342448f4505972614144a4892f12261bac4bc4505929e141449a427f84fe25f2375c3111d4909fe3de827e83630a94108821302f640340d883f104aa2fa213fc13d017220c43ed87b90aea15c400f827f0dd624f44b789ef073a39d2375c0b9027a20c43ed85750ae2007c13f87b90dd6270a13fc2a50422084c0bd81df050209fc3d6863f07dd04f63dc813c9bdb276c4e989d51df2277209ecf8f027a37b27c7c9c1027a3e947c74cf999f226a209ec13d0282415686a918c828320cc05c832f0fb6166c2cc90f520aa050287ac08905ba41562528a5e81130154086808882830b7406090cf02820faa09ec83302793e7e3da8a4b94960b727b5c17d0e092cde26a8b36827b02e409e82a506723abe757811d022e0fc2757cc1b0bde2cde26687ae8a0b0d9c59b413d9f5602e47d7832f0fb63e7c09e8577003a23b460d85ef0a0a4154292845b091923b61c48eae827b0cbc7d785a30af641040158723098e3fdc38280091ed604f41b088ed136e439674989c091db1f944d846ef9a22261205cc0b91fda02e43dc86ef130a27bc87a896f073a23b486146ef81721ee43774d59860a0c4448846ef8dde02e46ac86df11da44ba6accd5913821bbc87a88ed21ca44944de870b08be44ce721895e96072c0c892c9e71e0646a2581c64f1605447687291c513ce25144bb895f222b0c1462a5111a1de27d2875c45f0bd62552851c27f03bd400e4f9874313f53c0e4f0874313cd3ade01d918a9d13003c0cb91a29a43135439f4c5993ca426c53246ef81721ee43774b1383523482377cb130dde316405c83330dd223b47448db3228e02ec2cc84290e7e15648014e8981721ba419987951d123adc00790a30f9e156c2e78a5e9d6f37cc03e91e920213a264838ff508b11bbe05c87b918b223b437780b91d1202ec217873f04aa1f447794e8991da02e4377856b1b2e07042ad855f003a173c808807d0fa23adc16d8ef304923a249028705091612ac22d4eb784aa06749034d978b8e358e2b3855a98b331646acc7b9017131666b18b1391da02e43de86df0dba008458987d10f9e316475b8d590cfa06847fb84ab094a365c0178039001e35bc03c80e51e22028c02c4d978ee2365a6b1c9c10172358c3dc88ed13c202e44f387430f7a46a26b1c0b90f7223b405c8f030dd243ac34d864f1ac62c0e385845f13662c0c4d04d638c9e26b44cd8d6321ef12942e485989e0702e487588ed1e061bba872d0e513193c0e2b88835065e341c7818a5f05b6091c12a824d0e021c141f483f1050612ac7e150eba1d627027c7cf8f13cd43ae87580b921ee440e3dc89e6a1ef23b487580b90f723e3a87ac7bd01713e3e4fa89b31f1e277258bc183162d43ae4768fa4a1cb454c4c34fff9822) (q (ReplayFast.packedGroup 6 0x1efc4dd51ad9b6610e438184cb235946be12287a89c23384400751ad84e21ea2708ce110ac137962b48de48d571a94355899a85430a840d182129657140c5954d6d9ada29aa8d3c19f0cf145f634f86ab132d45be40e81f2a2571d94410829d1739447652f9204a22b0cc4777510d92ae0d9c4f64ff587d646fc1f74d15903a34527f0c6bd132d3e3635989e29f0327cc35889e49e3b19bc05d481b903607ca772c93b061a25b2718c9e313ee25044c48973222a256a70bc9f313b62ce44cf445788ae00fa708cf1d0ab52e060ac8b809a7b1adc35c89309a4b155402c4d079c122e9a28dc60f0eda146a149c21f05260a1262cc0770abd314e6d987069897384482a4a5994b2337c0d5802d086d2e7e5cf8a92986f12b47d84c0b8ed61c1a5f4c5a10b3204447fa4af1831e24c2518c2250e4a1c02415c22106b918be47b8fc888af114c509443f92aa0aa44b643d18f7604f63dc813c852b40941f5427790621b945f441f5805a172481e413d85721f1c13b829503ea04f44a78605106a0cbc7f68ee5236646bc21f4295857209dc2b884571ce2454c3718529065e45f43028e1707a20a5222bc2b9106a09dc2b8914908ae314c1ba832f223a41348d983f105ba470c0b2808906b9115e15c8835189609dc2b891490c5e0ec41d7882b007e181428e864307a2168c88587db0d36349422b482b875e0ec441a8571236620ac302803e905728c47294783906a15c48a48b0322dd18be15c883504ee15c48a487ef23b643fa22bc7e118b227b214ac571106a1b748a48d07204a0a5422b835701ce109c47c802f208a34f222bcf810cf509de15c87c704ee20c422b81f5027a253c3028609065e46b222bc277057220c43c183b1075e00fc8f0875b0c5e115c29086050f5a0a8c1ea910b0c911e0e13b87830eba09dc578878384ee0ae4415878323c246ec605478384ee0ae47188c3688af1484418910d0176442c8fd864908ae058c3c1802e9c6338c44794c37857220ac41891e1237600fc290862f0f4906c641886e503622fa400f4b4984562ec2578c22b0e02471460d47e9848a0d5a317cb4918350a56773859a84ef0ae43e3829503ea253c3de8277235e3fb421fc983130a26344c3845f131509de15c87c703ea253c1978835027a18243028c37003e3e14578843f0c5e09dc13a8fe107e2058c70d427787d60fa40b1827704e2386c380462f878e1dc463083e8887f297c1c384a50e523fda14ac2b9087e181430488350fd218bc2e4910b007e0a543c547e9857220d47c687e921ff3ffc4e14c3796060cec0b285751e221b7c0104acf867605948d347e9887e2b3c15c86090c0a1fa44794a45844a386c3824a25803e084a21fc2b923fe291421f859b01da289221fc5c9204a10fc1d883af007e0e5c85787410ffe270a21fd10b186e2f0c21f4fff9ffe26ea7bbc2a91eed42ce490892308be247a522c2b9106a2b3c5188f21086e2914255852d0c92190c0b187cf23f200ba522cf21148a42cc87f859c94632b3c2e6910b1c36089489590fd0b2a479a512ca450b32393c81e843f007e28c47758253240510fe00784ad1e42172421f8c5b120e289422c51f98cf6095433b515b92ee456c4b751bba37603b48fc8b5d001d46ee01c803b237548160d482e0a3ff209c625518198ba46027dfc95712be25747df8954a3eb01a416851e9805600a439f50cba19616828eec95d12ea0aa44ae8975124e42461838b3c8fdf20a43f78f8c9e3f0a6c77cc1cf04211a864f689e50c9e1a8247bc8f706b91a863508a669d5f0a6c1084e7580d202c271ec0271192107a5d3c491091e132c2974af18dbe0ccc61f48fd9df227a449e86c113311966269843e85731ee43e38c9f0cb22bc45d3894f18a60ae447e91dd001e470c0d6872514552e9e57889bb0cb226e432789a30f8e327c3de8967055223f449a818f0d460c1438d4af18cb226e44e189bb1fda304232cc7c7193e2bc432c8c53065e2e9c3de8833223a06a40d08fa9237a1c7c01f90911e3e003a5d3c7c7193e19644e18acf23d2489a32cc7c7193e2e9c36b8fa9237a1c7c73a8e3d0cf2196401f88f923ae0ec407691e6974f2b3c4e191e911e52bde32786a1174d23f657b8833054a1b9419c8be51d5e23f273ac8330dae0a9473a8afd0f5d47a61cb90c2a3b72b3c47950ff81ce386a848c42b21fe489a15cc22d23d242443ad803f01da0d7415c837e9e3f03bc01d91f323ea0b6478f8c2323b547d6077805918e63f228f9c075012e01628f4c75d045642428eed1c3035a094c78f4cf999f226aa51eca3d005d294639f8d2114a1476e077903d23f216841a884a52485475e3998bb2a25b00a40d48a5a959f1ca42529151232e2d348968f05159d342636f8d08a3a70dfc77b82dd035201fc0174bd38dba2f4a7eec7291fb939f633e80bb0cf11a9e3538e7c802f21344298017031607b28e2c0e706bd46f636b88f4a26f16ec0a8862697a31a7489b423984722f443f84c6f807e0f161e28c6ea18f431c6378a37807e0f0e1e180ef146d31be0768b5d0072184463791bb895a0bca1e1c76f04560f0c2568706a36b20043fe83970e82324a8d9c5710dba1f6a8d7c13d0f7a181c2f891af236646944f751b39fda270c636915ba2b625d267cccf9136546be09e8605065e20d430491ad807e0a743ae88e307e2) (ReplayFast.packedGroup 6 0x2c3e03e8eec956b3b8480545558786146c7e441f7829e087c0e081f3152e1efc2e885cf2022168c3dc8ef1017231bc8fc852f161e1d0455a84890aaa07da55ac9ff08822ad20fbd1f9120e1234376800f0346088c16f81f703012ad655a8f7f0d0a3ec632789b89eff277c4f4870b20592ad64f28ab513d92c3e80885d3243a003c22d819d044612245198b0e9de317442e5c3c30b953a262d191869a4b11f401f421f83e62a5c3df9011043e02e48fc8d249be727844c18c5d13c9349654b85a30ba2461c10fc1f3152e087c2e885ca98df00ec2558fb098a3260c4f283672331172e28d8c6e843f1efc2e79011029e00f401c83c30ede14bc05c87c10b96314410f800b1206028c22d85951a4a122210fc03d00720f0c628821f0ede053c3dc8c37001e45ac22d82510dda0eec8e64c518172053c2b6855f091201dc61b845a952f07cc79085990b36129454b87951be600bc078800f0f7e2bf60ce822322520772078c039078603c254bc1f315fa053a0f9c1f3146f40243b78afa83e728dc0a787bf03e62b743ca8df30ac2457425684a51f422a5c0178b130c22183c0a787b90dda3a2401f484f805600a462d873f095a46520f9d009146e15848ae84a5095a053c3dc88090f82204c628884f00f607cc017484f8ac2156c2b6884f1d96003c0898ec1067e0faa760c6e12069314640988090ede1efc51b856122ba2a5c7d084a5095a053c2ad856d2052184430787b90dda314403d8299190200bc1f6825722fd38464f689571c8626126d6d1ab1fb2243a628c55b0ada158458d884f001e00a4528916a97d31b248fc4b55866e314257ed0631b592b8e0d0867c952f101c63844b7897a12dc3124909873227b244cc44f08111bb6376801d0919213e2ad8ec10ac11e4e33c87a9069709c40be42d587761dbc40b414f8f72053c4df41f39c3645fa0a7c14f03e6171c53f8a1d1e42166425282d50eb2119c12f834b0e3e467a301d19f1c3619d40728ebc85ab0b540a781f30b8e3c8453f87bf0c0602e43c98aed01d61cac8d3800e8f2707cc2e38a1d236207cc0a785c70b3229fc16a8a1d094a14b4790919f16aa386a301c14f03e6171c50e8a7f078603b401f42d583e6171c50e814f0b32129429682d50072208c876439993d2255c4c2917913bd0b560a781f30b8e38441a541f3829e1efc3dc81f30eb207fc16a860307321c7c7d488f5225a30947bf919f1ef1180e01d84670ba640442e78c1b1a5214ac3d48245049e09345158b47001d0eae694803d09562fa4007870300fa05f488f42d583e61d643df87b903fe0b541d5814f073200ec23385d32022173c60d852b235e1c02233cf210b32166c25280e1183645921d5c71f1f522bf433c87010f5205f414d88f8873307cc3c981f305aa1efc3dc81ff029e1d641a585d30b9e306c29588210f490d2e7909147152d0b560a7875904bf28c447341f38f7e07cc3dc825f11fa27fc1958ef084bf07cc3dc814f07561efc05c834b12120b5401f87c1024246cc4c8825f0732102c86b867a8733259c4de897d136e14446e48467088a217c3a383990ef241d43848e0084bf26f44be89b70a2237244dc870b0ef2097c3a2885e85ab1ee40a781f307561efc05c89c10ba20b54790914723d90eae0f9814f11ce0df401683b3244107ce70881f30f7e053c05c834b0ff22424895803f0242213c4e08603133626544a589791b920d9c7218b5711321c2438585a3132e166c33c80d103062b4c87a8eb104ce0eaa301c1210e8202e42c1897d0d5626dc4de8dc50a2237043bc8dc90e161c444748855110a26e428887790e122b8c33c84450306253c3018a6b0c520c540a9484f8f7e053c708884ea257384448481f3029e0d2c01f89c112fa253c672ce4316ae1c242d186ff1e42166c25291649213053c3df8a1d09562fa42e7890883e71efc0a780b90ba207cc2cd8f210b32339425280e1143e201c8b24e11829e239c01683b306ee48821a5c14f0f7e0f0c708834b0b4640448bf8709007202e4672910d8fc22702816c7e113d90d2e0a7876f078600e401e8f210b32166c54b84a50696467a7f2c85f1b9138460a7916f138226f41e18e110b4640448bf872b230538463b783c3007200f40a78f210b32166c252919f1a2b1c248f14ce58ba240b47909147086a3f94285484f817227a44ab898522de1f044f6910d12de390c75887090e16060c33c89de829f1ee44df87b90c0e1efc308860f029e07fc895803e829f1844307803f029e26421a5c4d31d86386c33a808514c1053e2f886070f7246cc12d83c31a2a27043b78e110f7e25f40a791ed0b4640442c887e1043e1c24381414f8d5627042058c5f136e26f46728dc50a2237046e4862908ce11b442a8873029a110c2228011109e28340a781270246246400a834b01060cb40f08219018a41d40b48a6e9c2346cc35586110c1e00fc3b78607146e3454308860f0b062704708899b132a252c4bc8dc91b8a0d9c1558b571c8621ec2d1870911be45ac00780410e0235e610a8d789c2317c430391b3146e345412d89c10ede25f48dd8e110b46172c8c051bb938225f420589b7137a253c6728dc50a223704314846710aa1114506812702462b4a708c6070f721efc51b8d15138225f43b7860f08b21844483894f1c861c248b58e10946f18443078a36a367))) (q (ReplayFast.packedGroup 6 0x21c52f83ed07d60a7c126824504a20f6419681dd145645d4044814a873338444ab8d6d073128560d48678940f021c4d149098246181c55b47a38f4600fa478c1f512f9213e1e189c083eb048c30381f51a31206e255876d0246181c52b92190b424874584480f9046048a405c6cb1c0120264898f7712911dbe3888e588787048c30388f08687056458c4239936226b45a889a88247021c11c81230f7e327a091c2390786048c1a1876d0d6b12ac23e870718de002411743438f821ad40438f9b04720f0c09187bf0172268c4db90d5138225f401f89bb12ce0ef41588d570d56253c4de87e50fc2372438486771c0219e4205893520ea060c2a481bb06861ec40bc8cfa8ddb37046f88ee88d6b0f0c68d80871f36048c35590d5138226e45a889bc8d5720845b4417f82fe076211cc123010e08e4863876d0956286c2d08faf01ce28f211cc1230472485440590388d133e64308c17b03bd183e4b38309129d180e06d834c8b97069c19882da8aab060c73e45538d7a1afc49842938a5e27c414989e08a5f1ad466589408a37119c4f8851593c21adc4cd446788ce3e344ce447b934e28544e943c382461cc4091876f0f82021c7cd83c3007200f43df80b9134626dc86a89c112fa26f46ab894f16a226e43f08c250e1245ac8bf867708f6281c900802f0c06028c86e448195fe3e840ff8fd1091111ee01c8c37001d119e3588fe088373bbc49f43ab93aa1a944eb439b9872296a0c9c88d032507fe7d0906e82471844307803f0246021c3df813c82471f041e180870f7e3e6c1dd876f04b617c44db897d21aa27044b3812303fe26f2091c2b114aa1f846e086250c4e1c2464787010736048c10a834e83ff208414e81ff0f4e1eb4384850307550f16393850b1e3a19f21cac3e907de409452f8257022a0e521d5c7e30c520d8467141f7a2fa266435b89de829f47c44d640f18d56266435e89e8810f021c3ac814f0f7203c40fb85d32022306c410829683ef28741d581f7010e1d64233803e8757021c39881f78f72053c04380f103ee402214bc2a30f4d07de0438821029e33cc3ac829d077607dc3d685d31d6a158423d855c83ef306c01782970f4d07ce0728d94817f0fb405f83e88383074400d820c81e31b3c0ff40eb85364742043c0870c0e053c53f856501d601546f540eb810e181c53f814f1b9a206c2e38a1d01d600fc04386070b8e053c2b28a7f026e208c32340eb80721dbc42780f0810f053c0e08433085e021c0f987bf03ee40a42e580b9078a106c1d5803b01d6166c8f985531a0e2c3c00e43ab807e313c3b683ab2021106e0a781c1086610bc04381f703e640a424083c588361cfa0fbc14f038207cc3df8087085e10940fb83c5001e2bf410243c58382021c0f981f7078a00fa0fbc14f084a10bc8b783c5086600e41e1876f001e45ac39f825704aa3af417085590b3507ce043814f038210bc307861103e601f401f876f0f8207dc80e8c7300b2165c072802f1932106e12b8255168d07de8088591156a32620f9d009029e0704212842f010e07cc308860f08661dbc007916b146e1cfc1288257109e20244098add02ce0fb20f9c80917c1021e0fb81c103e6053c219841b010e172c28d876d0a2a00fa28dc1f7083607cc28d8c4f1a4a404228dc1c1029e10cc0f980870b9614560758e890b3507de3dc81c10816053c219841b03e61efc04385cb03ee10bc48484810e12404c4dc4481901e45fc7bc441b83e6021c0a781c1085e17442cd80e5143e203a149c6b9127d07ce3e081c10816053c219860f010e184401f83c320521ee40f987bf13fe07dc48485f10ede00241dd89b920260a4c38490110b224682149c40b086624242c190130c9e2d0414991ab12b21c2c4ae4293881610cc809864f0cd609040c1841b04b6117429f894f031e146c14c82930366461c4e086870d1213043be88e50e16139c28a8922852710bc2128293041a4584240451b92861c2c49f441b930e262c8c4898283e7053c30780870c2200fc3b78afb2039021e0f98087078b146c63740878f72053c0e0843303e61efc2178425081614bc2aa83c5001e1f04102802903ee106c04386ec8837053c0e084250aaa003c3e0852f078a07cc3df87b9083507de4f889e313ee1c2c0fb46ed885e081405c843313fe102c48486ed0e822e2c0d989c1230e31442d18a97090312042ae4c51990e3d844a881bb12692a5e0cb8a9697173d244dc4a97853e0832102c2051ef1106e05c843313fe10bc205856d0836341c017801b1c6224243768741152e016c7b385a31be6193c652866b031e3ecc84d8c5d127d2a5e5c98a9718a2255254bcca11726193c652866b059a3ecc1b3909a8ddb34a4384901312aa260c67289e48aab155429787b9029e0704219842f084a003c01f87c120561dbc4278701146600bc0b3825104aa06048d18aaf067e0f9a2aac14f038210bc20d802f0ada1ee4219852f03e61efc20590c701721552297d16f03e71ee40e0840b029e10cc21287bf205207cc308860f20121dbc007916b0e1214bc0fb45559a0e006c01f87c11c6245fc384852f9212087e80989551306390c4f241f793e2278c5c589ea83e7183c86341c1829e1ee40f98a972022173c2e887bf043e07040fb800b00fa155405c91f9156a2c3c297876d075514be297845b0dd9) (q (ReplayFast.packedGroup 6 0xbf417dcf09091e2e9c26582a1005d050604b801b066e032c03a82fb16aa05641eb81c9017e020c05a8aeb001e113c203845b05fa025c5aa801b066e032c03a80b507ae05640e4800f089e101c01f8e4105323c240a0821103463e5413c802f099e1c0a22dc2b900c216647d18f0887af116c17d801b066e025c0658083016a2bac1eb82b900c211cc14f802f0a3212748a2849288e7116c04b801b15d60cdc06580830572018403a80b504223e640bd800f0346113483c802e88b702d400d86d508a2124428c802f07c3068c14f8f9887af02fc04b801b066e032c03a808315d60bf41eb911505e50f5e19b801b054a147c1088f99092205ec226800e85fb1b8437382f285f702fc04b8b55029a006c19b80cb0106016c57585f105f6325437086e70daa1ba40308a3d0902189c7d389b085f7025c5aa815900362bac0fe41c98332072401f41fd8c2a021c30c40bf83fa025c05a8b55071602fc1eb8c18817f025c5aa801b066e032c03a8083016a0bfc0078159089a00fc7208299089e0e2c05f881d10521f120fec01b066e025c0658075010602d417f800f07162bac0fe802f034642720fec423091e122c3738519229e13343fb413f89aa17a205ac33700fe02ce0af8c3a813312640174097866e04fc04b809905f602d403f80b303fa1b9c37083e108b507f61c5910503fa0bf41f3445b8f8243fa05ac09705f60f8409f86e900c21b9c37080b5066e30ec806816505e50bee05a82fa812f02d404b82fb8106157c56e84d11dd9025e1f0813f0dd2018437386e1016a0cdc00d80971e2205940598ae705e728f44dc89bd13821c2c6824061810e018204bc13f0dc2015c37383e1016a0cdc00d803b0072025c0a28159028e30ec02d807f146600b417d847308ee116c2038a3709aa0bcc5d1881521fd0bce0068ff705e62a642f34a37828a28cc0a38645203e135c50f8a9685f70514519805b0dce1b8417d91750846122c29184cd099e130c80f8a9707161fda17dc1451466051c37086e7001a0bfc51b82fb09163e84266901f152f28f44d18481a0f612042a542fb85fe003457f8af5203e0bec8fe4a3d93ae276c4e98fa716a128de291848b15ea191217fc1990716427217dc361103504fe1f080b5066e006c17f803b0136056461f8f63027e00347ce413f816a0cdc17f8159187601fc1f0809b003600ec784813f028a45d417d8141091e068c16c8407005e133c1ac827e85ff02dc1f080b5066e006c03a807f01660bfc8ba82fb091e113401f80a505323be217dd1750846297c017829f05f50f8605a833700361b5450e8a37007e11441f080751e1d28de36a8337003641dc05a8097028a05640078c3b089e01fc248848f099628ce52f81fb005d28760e882990421286e2288a078a32123234acfd308622db205ac6950daa02d405b4695816a0cdc34a82dc921311e4017849f0a011a5634a80870ada15cc427c3610716206e4e08fa70fc91a5600d8337016a23c42b6857310361a5417183610716213a478d0bb0dc230fa427ccf921ca37b240dc2a50dce1a547cc480f866e2b9a34ac1a7016a0cdc57390ff0dce02da240cfa70b4a273a17dc47504220f9c17d81de88eb00f401c829904222abc1f343e1866e006c61d8491091e057c26583cd94be41cc01742ff814a06640e5820e816f0cdc00d82dd1dde2b9c16f8eed033202dc1088287054a0a641e583df07ba2f547b180c518760bfc1e6803f07c21f1404c800f089a41e21f0c01b066e0b7405b821107ba031414c8eef15ce3bb416f8199050e0a941e583df17aa3d8c61d82ff079a00fc3e080a5001612046388e94879b15cc04d8097028e1f140078087102e41e420184070bce1d0423a84d70e1227fc3bd89bc85ff0cdc16e801b016e08441ee80c505320b7c0cc8eed05fe00fc04b880f001d0bfe22887690d3102de19b82df03320b741ba8eed15ce006c0f780b71d4a031461d82ff0ae60f343df81d10d2a1a5c83c800f10220f1c01f83ef0a3220e424684d319190f3619b82df0332213a05bc33705be07bc0cc82dd07120e1c1ba8eed1dde006c0b28159079a0f845ea80b7208623c440d803d039e0a043e280870c2a205a40dcd2f007e146440d848d09fa28ca40dcaff103523c619b82dd07120e1c1ba8d2f0d2a28ca05bc01b016e23c40e88697007e146424848f185fe077c01e828117ce2e9c22d800b0149213e19b82dd070e0dd469783890036031417f81df050228ca240c33710220b741c383751dde006c152829907be0f7401f8bd51ec630ec28c8573091a120440dc4d31fed204604b8159179d203e22790788f470c541578f828c0f1b2433b44f389e613fc32545df865e322a1ecc6dd078715ac7f54399810a0cd42b7900f019d0b561c588290fe507762ef8e14824b0b7477b80851fd1048e4b08e43128d02e6093812505d9021e3dc81230c0e0e6405c81230c0e203c3df80870786431c8c2895b21ee3f3416a81dd007d02e6091860701720e6601e876d10361ad205cc80f0172048c30382d5137a1d643d141f58e4a0a5a05cc80f0786048c30387bf0f8207d405c884f21ee0b5447889091022281c01f8aed046207741cc86a5172604843a0858312ce183c4a786ed178a0d9c1668f3510f621cc6af848287331dcc4b7895706120e620eec1230c0e2bb40ae82d50f7e) (ReplayFast.packedGroup 6 0x114c19587c305ba0b6c02d808904aa066434b859f0b36132430b84f718e600bc256803f08b6003a34bc48b193a270c4008397153225f426d839d0a9625a42d2896a8d1f25c4187892288a7316439684528a2b1b44152820a88a7114c1b087091841114e62c84d309920cac16e82db00fa066400784090d1e1eec62c84d316da0cac70c84c9113213542ad82dd05b6102400f8a1d08a600fc63787bf0242060c02d87090b0218743e1869704c6084414389c3137e14544dc89c1132224644b389bd136a2d44336830f187a1e042da8aa908ca217c058888302a91456233851498df1eec8f5858098b30cac6458a5f1e1931464e089c312fa26f46fa89b4989f00ac70a820689871d5c39187a909861bfa61fc0e10b3d30e639185270f4930de0428560986300e41178c0fa04a0ec41f643f582120fd2308c6e50ade1ef400f861104212f864d985af13a12f564d785af13991d7e3b0875f007d2f3e32486470a5215fa5d9c08713691bae48c89351322268c37589b8974f26a435889ac973f09141534b8b92fa0ac44b34b818aca35da283c2b10ef21dec2838bdf2112397450641d982f6076256ed01115b92dce0c480011d520b2c0828cc684b3404412c4b698ffa09bc4004a9b866e2a6a5a7c6e115792d1e19788350fb52d0666b9131010645b47fd4b1f8e4e1fc433b8b1989a2384a2f0c7f50bc2306258bc4d30ab52c3e20c891495ff156c2ae84d313f92bf61128ba495eb0e048138efc95db470c16d4aeb859e0b2c082824311692b6625b8548956f06ec55acac10e9a139434548618e4e218254bc18919ea1eda11ac34f175608d410c4a939a5a2d943134a7d8b5247ba51ec2a50dce2eda51bc6e514f928ce36b8ad8943715c43718e0a82c302040b080c6940f1b2434c4787805208943c346118c22084a502c11d0bd9273e26584d10c9123fe4d985b913f523c6033854a902b021476c481189a20b8487d85590bd11b1e3de8b0302ca30c4567803b0d8d203e02d80830a9626ca38cc8350ae24522202cee1023a19f426884051d7600ba319c32b0c651b5604387c112d1030e29a8e810fc215241218105097e214c424802710e2232447f86d50e3201b416080c30f6d1c6600180471e5d1b5629a8549097e106438c44e18006011481f8d8f09c2125a34ac96f16e625da344c4d314f5186678e8d968c2b051c06645e78ace37aa2bbcc8313f514164db89c1099f16a44da40539526014c5cf4499a3be25d2247c9c3010e122e83d89a288f3326c4be44779cfe1534239c99f0832279222dc0dd21b911060dd84450e8a1a2a211c6050a3a190a1f0cedd06b10f5e2b78c5885ff1fcc3fa872f17490bee3868f4285e706a401741ff8886111450741419f4e273c4ed85a51361030e714871881832c5c2a640bf828e07f205bc44f084e123205ac02f151e2eca04bc3370036025c24580b70daa287483b80c1005e02d4152907d1f3202fc01f8159018a01d40a0844f169d02fe2928a1b0ebe134c3d440b5816a15b424580c1005e025c05b801b066e1b5450e8573017e01d4408803f0d2a2f3c2288a1b03fe134c061821105e60dd46978703003602dc36a8337143a02fc03a881120b10bce19b8505017d030e1ee82dc817f122c060802f016e0cdc00d86d520ee02fc061844f001d030e05b833700361b5483b800f016a006c05b86d50ada15cc5b681ff1131030605b86d507c102de05a856d0aee02dc060833715ce018406141c989461bfa061c05b0716268c83d8f151c1d030605b838b091602d42b68577012e0cdc00d81c9053e0a64017880f00ea030417f800f05f6030c0f782f30f8a0f361db830085e720741de83ea839302dc19b8ae709163e640d1802f03320cdc00d8211016e0e2c05a807501822d3c23a83d705f502de00d83370392016c47880b50aee15cc2b680b70dce018417942fd8e162f2217dc423007e113450341c9816a15b42b98577066e006c0e4844105f623c41e682a51f2e06cc4df89bb174226e217dc0b5039211c423c856d0ae615dc19b801b00ea030417e8a0505f6066416c800f089a00fc1eb8211054a2a5c043883907d605241d890ea87af07bc23981de85f715b42b9845b1f3107260e486e12229072605a848f018201d42458477039200f42b685730aee0cdc00d83d708b6084417d8f9902f61f0416c814110722c7a247c0b50ada15cc2bb8337003623c41eb80b68917025c19b807f02be2f3a23bc3372322025c00d833702b2031401c80b50ada15cc2bb83d708b63e6417d82d908e70edc5c0445b854a0f3654b808721fd0bee19b801b0d1208420e4c0b50ada15cc2bb83370036072403a803f11e20f3414c82fb07af1b9c0308a9685f700fc0fe82111f2a09e417d85250f52134c24642fb952e07fc6078702839302d42bb82fb0392018401f82fd812e006c19b80c5053211d416c8f98839302d42b6857303921b843738a968393006c19b81c9016a15b42b9809702822a5c61f8e41007d050619b801b0542050401742fb80360cdc0e480b50ada15cc06088f1079a0bec54b86e702810bee2b981fd0ada15dc00d8061028207fc00784230b32133424641418036149424680bf8846003a05ac097066e006c0658aeb016a020c05f83d70282116c17e82b900c20bea22dc3d7012e2d540ac801b066e1b5450e803e85fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2094395910b01de2a9c5568ae10c0a1ad2570c263007d2ab63b48aad007d2a9e1148c0a8c5f18bc01f4a35895a10b412c48258e56442c51a800f1e4217c43e180ef010e2092540c671138528d63958e1b01de0394885859b010e17c43e1882593861b1e4b3867198da25f20ecc1d90e561ca44fe85e707a118be8158c0a83b31cac885859b0be21ef4077871f0f76075c75c40ef8e56386c07381d901de0f4480886711fe2179c671807b1d96327a077c087138603bc3178e1b01ce1cac885859f0be21b1a317c62f01de386c38487e301ce0d843848e7b02922d7c369ce1d11ee00fa363c6fb16620d7a338c0ef1c36039c39586708c5f0764393871f01de386c073872b0e5227cc4ed89f70c5e26c4338d0110b3e387437d8e8506bd18be04389fb12ba17c407a862f0ce225d418488030da6168c2db834101ea1b1c11f88b48d8f25744ba830905524774167805b0d8d1b4e15486270c4a02e42848c8f047e335c5b2467181ce3b12317c5f101ce18bc76289748c5f021c4fd80f505520c247238927059a200c02d86c70b46189c31280b90a122d92077ce1b01ce03bc64f811d0b3503be70d80e715021cac393910101de003c770811b0c5d076670d80e70e56209437d85a10e56209437c8e1b01ce1ca41bf88f7010e308c01f8e1d09f62ed436988ed21f6076419786710d321f12412cfdd248103be88084ab0b420444077802f1e0a003a406c1650ae619123f7c11b174a174403e824715e915063d887e10a82199a3cfcf5f09aa1fca13ac27520991b1e0af8ee28c2b114c40543d78102174c2ae43998676059456786150d8d0cd6041833500420e641eb8c4d086a386457082de87af33e419a856f169604e41eb80a48f2f020c40647519b66317c76186fe860b0aa432783050d462d121c1c1bb060a1a8c6ef42ff85fe0e0c51a8ba50fe100ce01880330ea11db61d983ea890326b44e589f313ae16a406184808d9b1b9419c8ea110660a942b58611007a2e720cbc1970425197630e8d11222644444bc8b7512fd0f6e84783db140a417a2f0c76d236111ee2f089b285ab0b5454589a285ab378c72e82d50f7a2e6c37188250f3e11ec19d87970fe2168c4b3865d1482252a23dc8250d9a11ea3cfce5d0f7a1fba23dcef105aa1b8c5cd8e5d0a7e1ef43cf854908f61fbc29f84191022264c67f894a8f2f1cdc3cb8a7b154d2f5e52786fe97371e7c2458825198519764128cc3104a1974366c5a3197d197677882d50d9a1fbc3dc8bd719461b9432e8b9a9947270c1ce8f0e89b7136c4d9465d855219744998cd513551976154865c97373bc416a86e50d9a1b8c3f787b917ae328c4e18caf073a3c741828931173624f278ec2d50dca1b348714bd78e422f5a3f7cef112aa10fc4b691031de20b5436689df0dca24ec18281bb05d60e5c1ce87ef13051e7e16a86cd104a1e7c09e46eb8dd6253a16ac72105a93c3e4a489831d9a2612404c961101225ea657ccaf12993be61de83ec995f26ac4d48b431265328e4c28979173625ea04ec09d001d0b5641287f1195e2cdc2ea85e305aa328a77bc27f05bd328e24587b91de22f5c15289c30f7626ec3de8ef712aa24ec4c1896d060a328a77bc7bd17262dea657c825195d2c6658c87f09de31b5c4128b1e87030e04741835d00aa043457a4eefa00a00ac08b8fc09dcf059441b83f09db71b648eb4ec1853a0eec1f74ebda0022ae275dc7a907be1e92672c4d519c91fa61f387e91d670a9c752c27106ad3a565d1838d1f953a2614e907e961f05942b9864c90232c3c48b43c58e4e34341e288109be713e475f413f8fea04fc3f94c1990520e2c65f8df318313a160a481fc9cbb1c8416a4e5980fe0c8416e481190221fda03cc079001d38c639e8a149c5b11bc84c4df18c1637c2709c08905b9383e27f81fc9c170bcc16d4e0187d60fc413a82a69be70cbc4764df18c1a00fa6e6c32920c936564fd89dd17922742038c0af0162010c038434b8f4a1e9c2908ebf06961c0a6b6cfe704c5357e13f867c87eb01a418a870f1abe153456687b507e9357e03483151d5219943d182d30212387a692c69d0e8a48fc3bc4d1b8c9e194c0e24d19a2662632683c70109f21c12264c7010e0e13242574cf98ade0cd404180ca8bc316944e8414f829e269a0eecac303ba1782679cf571d0133b62e9813c99cb3b9c8228111005d338e2b38c830aba35cc8af4cd785524242665c5fb1fc9331e6b78166994b14d473f85491e66019c02f8e84993f08b41ae474f8e9e0e7c3ff4c9992d631b44c04abf906e2afa64ac65519d932362198ec08ed700fc0ea902b0ed60a12641cffb209d31be70d8a958cf219dc0d48a94989f0214610c5dd0ab92e6612a81ac95331b2c77744578fc227ea203c32b1d6601d46108c4f1d66016c229809708b6287470d86590e12101c7b782551a421a4c3dd87071532098c8ae822b08ad2a660c18a9909162e644d1414f829e18925ccc54d1cfe2e62627ceb300ea114c04b845b143a386c32c832b189e0b6a5cccb99138d313e12a81990e7e003c264840898430b6c0cc800e84f73fcc13d8e2c953327dc4cf89e513623e046954a1d805600a41c4807f210e1cfa22dc45b189e287a22dc32b143a0e2c19582dd08b6114c8288eda943b2b9c03c8a1e8d2f24a4187897688b71fac417881d0716) (ReplayFast.packedGroup 6 0x19f22accba50352179454785590cf936563878a229adb16d442b47478e8e3f1a265c02f1ff6190c265855a9ab3255c4d58f91124134966ac890f0616251a652c5af1949346648d80691349345641885670fb533e62d780c299db0c8470c4ce38176365a19ac7bd0fea1b9419a40cb80ee032a65fc837054a32fa66acffb1dad32fe2948fce980f16d46034cafa3961d9429486f10f4d32ae290843a8f23057441b87910a4e303a651c53508323a6a21dc821087530fe0cc8514870b297c1e58384986f15cc7694c35876a449a605c83714be0fac1f48163054600ba5decdf1102d2e76367851f0f492e6e0ae8ef896eb214c17d81910cd92b06560874d1ced20f620c86b70f6219ac41e818f0322062467d884d10a6130425d855108da01a400a4b4d825205525a5c6cb00c12d1618482a91ccd2cc636882a51dfe1ea441b8c28857f193c3db8a9f057e1f8a330c165106e2a6a2a3c6610a8d2bd633c8a95035206840e94a6382f606aa52cc6a9147e1ecc59d4a35830628ca504c18319ad1fd62b78f6c8d13159c750915300420e622edc8270bb6159c2ad87f50d121fc2341c7b30d060bba500c1890e3634e24e8c165064a0fba412c5d121551ace359870f031a34aa3ecc5c311e11f5e7319125145d1f562fd81290c4d030e0618e7e8fa70abc03182ce8e371ec43da871a8d6b04bc09a90e08d3b208c587465d82ba192231ac09d01ba445a2d6c5650ab515de2b4855d1ae601da2b1c69d228514b63278d2489e31d748d640f3810e2d3203ec75718ed003e03e800e81bb0374007407380e6003a03bc077001d01d603a800e80ab015400740418082003a005c00b01e5028600580a080130024079409f8012027a052c0090149133e4a18b79133d106e48b891b1d02249a1edc5350b590f0e04085dd0ac50ae600d8a08822b01643938709022a27044d18f191369045607781151c361ca438f841b136e1c9c02c89c10e120ae208ac6df0785042e08a810b193d09d602d8e7e81df1ef439380590f721c7c38480ef04ea439c1ec84cf0e3e03bc861427581de1ee439380591c361ca438f870904ea106c87383db099f274478c89b287b7439c20d83db13923c644d543db8ffe1d0c4de42758f721c9c07780590e1236544008059193903be3dc872700b203bc3958e1b0e521c7c1cb8275099e0f6c2968577204a2f0c7598cdf14b243a4201863509e21f341f346358a660504384810b02ae479c11586f9007e14042f887e11c2d14b61ed84cf04ea0e5c3dc80ef1c361c9c38f8709106a058c278919321be3462278c72b0e521c7c8128bc307da337c1538e4904e243a438343db899e09d41cb87b901de01643958e1b0e521c9c38f870907b640947598bbd0fad0f6e1cb863507b615dc0b18e010fae1f64153803d1dde17c48c981d71a310f6e31a8361140a045429683ef0fb20f6c0a087e523250f6e1ed864d09e2191a296c8fd050e0a9c01e80390a5a197430d87d48cbb444c3778e25222118d641a85778282344432e8980899f1b741cb80ef0e3e133c86f8eb8899f386c394902517860d6461a8cde84eb0f6438f87291c36106c3dc805901ea1c9c3848274883720d42ee856702c6379a13ac8fd04ea27cc4f69003133e2c544ed427584ea106c15c8938883723f44de82b9138a27544b583a3074a1f842d9841b10aa356c506441b8516389215cc4cf0fc109d62bb87e083a71774671418183420602077ce1b01de3b8408d913c81df016470d87290e4e1c7c384832f1de619d461b8d6f1a12297c072883502824432072c3f104ea0faa02cce1b00b2039407781d3057233b43ca80850cea15743e982de83a71eec077c0ef0f861c9c4e0871f1c36016407280ef0e12021c39387e306c21f8441c831d03a635bc86182f9872e0faa077c0ef010e1f12077c10f137e1c2407787e103a7016404389dd01ca386c39385a311fe1e54042867514c61572077c0e500b203bc3958e1b0e12074c4c087e31e9e0d844bd90111029074e07287270e3e0164395872903a60be4187830d0c6a24fc76a841a8c6b039438f8059073a1c243f18dd918da2a841b08ccb123a101c49c41d38e3e01640e982f992e225ac0f9ce451bb230047f241d38e121c9c38f80590fc2168c3f1836101ca386c158839d18da285c7338aa1180a20547018ccb155a269a087c7271381039639389c101de345203dc7c3128d0166395910b14021c9c02c871f1c3603bc35a8a3515ea021c384810f001e039403d8a7f1bd617c431a81f306c238443f18b3f13f5043e70d872b2216393c08782f7007e20940e942f7a21635b2087c6fb187e40aa02cc72b01de280451a81d90d6a018488580871c361ca43ca80850cea01640078ef505c21f1408782f71c72167a02cc085010e0394779805905f21f1257ac70913e6261c72187e312b20d8440a441b8606106c18b920112452b863fe8cab0ffd28060ec80870d6a1c9c38f861d01de160c70d80f50e1226f450089c1138626fc4dd897d0d4a1d0c3fe84dd0ede370466787fe940326bc4bd89b1136628044d54aad90be1bb2500ca010e861de43f08dc1212d2a9e77a822980f20b720e9c22903b2021c35a871f01de1f140e98181034244ba412c19b23391ad638f80ef104a1ad425586fb154e00fc0ea8087030206840cd912e954f1ad43958fe68d6b)) (q (ReplayFast.packedGroup 6 0x390c260884910e20b3442d889f1d02156452e885714d611a43db816f108619544dd429990460c0c18989350fca222c6f883bb05320fbc0b287c12355222e2d183091046021c15d87c1235625a46f28e81191115be72187090add1b567608df0872b0fa484783948d833ec44dd4631903e205c7e68cab0a420a8c1ea8ffb0c9115be3608265103e021c3fc80bb06ce0aac15d87590dfe12542b787bf0d562ef436a85f10c16472c14e83031d7e18b43188caf059a156c19b848f1a3235643db85890c9e16bc4d446d58eb2207c3558bbd11c63b02360c265103e0aec3608265103e1b541de83bb007e37c465585210ec60a8c1ea87a50c92192c7fd86d90cfa3b1c87484030a011b5635582650c1637c43b2867d010e3afc37f46c18eb21c0447c86898db63bfa30bc4f71d7e19f2278c6db054a0c8c10943ff814e1602132c08707fe271460480bb06ce1f9464b826518ce1f740a0861709e20d9c3f28e4309821c241558a6b059a29241208049086a10b44298d2910f635e230bc265010e0d9c3f28c6707fe271460480bb192e1f740a0853f1c86130415587b709e229ac1668a491b7a0f44205843310b6215c6a78993113e21bc36085111a3e1562278c3090da90ffe04380bb06ce1f9464b826518ce1f740a08a7507fe0c243e0896a87ff0d9c53a87e50b6a14fc72184c1055629ac166824110b6215c44f886f08d21edc1e8816f1492102c21989950ab2120c00983ff01a511a62c38cf502da43d21ffc3ff08d110e6288842084cb021c1328821010e099405d8439139a2714721875906ce1f945f585a30e120aac37f84f10adf0e5c6a291f689e3021c40b87c109ee25a475f83091b0910e604380bb06ce0aac72187e51b6a29d42608c970b6a215c3e0896b06123ac47688a9684cb0d9c721870b04c90f4612090570b0909964eb8a75139502ee75c836705560f4405d85671bde02ec41a83d10f7a09942b387f90fba0aec18187db0f7610e48ad839d23ee26f410a8c5d1c86168c38487050e02358c6718df28873159c41a83030fb61ef41ec86df00420e6421c426581760f443dd856706ce0aac15d87bd1d421a2421c8a6b059a060c02d8deb09e2315430b89c70ade25445d5839d04ca47da30bc5670dae308452d456f992a28cc4ef42658f7a159c750868908720b340228185108622746c8826505d513c61b382ab08720b34535892d121a24f449b8bab073a017464a91f7046605b4069883b0b66222c3f38715032910e615d8d25125a0c1c48640bb936e185c05d8a350c2e02ec1e88367171e0aac168865b0fca390c2608c0914ea1dcc29f87f91a9e08c46d5823707420e741a680d1008a036c43f886f00de0c4465886d71ef21ef45f2892c81770d9c3f28e430982302430b8773055602ec6a78dab073a32e205dce4306ce1f942608c0914ea185c1e88db50176216c424889f10e210e40c1818f0ade24da21cc53f06ce0aac5c782d10ab20c1c65840bb9c860d9c3f285a30e12185c1e882ab0682237c5ab82d100b615842ae80bb0ad610e46d984f1228e00ac0168eef1ff2098c27f8f39045e314a5abce4306ce1f942d183d11b6a130460482ab0306063c0c4885b113e120c068859b0be231b43de856f1259185e30b9179137928966c889c98062036a30bc9b70f760d9c3fc87e50b46390c38483d105560d0453a89c9009a1b7c4da85550ac210d42168e770cf231ac30b916293931fe44ef8f030f7a45da1e8c3d10f7628946d289a5138e27245ab8f6d123638446584f6d8f7a2c0c4b486d71a06272a5abc7dd02822d5a6d2cda5134528961b38a2513563a044e44a258556193c24587b68adf3a843728339054a15bc2b58a249ecf2274241465f8da23bfa2aac05b0aaa0b422c2c65f0b0911a636184689a7f0fe469f4f638b6a1f927b0c82f19853d5e14e883702ca3b9c1f78ee120b917b601680290bd93d2642a84b5097e39842a74f139e2615223c5c78b007d3d0e74f803e9e6725dc18689449e5f021c4e14f218d8a0182160c2c11711290e0768a428be71b4403045098a1217cc3124f1d836a0bba787c3af22a212944794ef187ee125a73bce771cf93bbe13181fd0b313b8e364806095f3194c76f44058e4e29c458f8d0d0fe210143708af8856f0adc5f748b5831e1afc18988b51b2a08ec71480169db3171c0768ed78c12166a759c101020a02c26f4c2531bd139de0cd81a5005e32a47bc4c198dba30643dd90fe8dbb0f4475986dd065e3bd43dd80ef0cf219dc0d48431084e297c73b802e9d671eec36e80ef1d653b5621884929d9705f401e8ebe9d6719e433b88f90862109c6944e7b8a161c9c13f86771d7e10c4213803d02fa34a2516c083145939de03c913c9cbb0084724c5750f7a0e6271cc15d181d093e581833b02ca0fbc1f5908f049e00bc08e81190c9a374424380209a531c0438284f9095d31f66948c7d0ee1312e625813c9c4b15c43dd8f089c3300f401c861a88ab00f422a4b218d820a2c3898b20818303043354e17a00627b2708c3671eed37ee3ab8700948f01e488b46d38da603b45234dbd86da36f46fd4ddf8716039416d4a2d85be06a451682dc8ab301bc0008fa48723377c5d283910ab1377e6ef8a8f010a0e4c76c4ddf9c22377c33e82d90fed38462b08ddf886a48aa2accba50352156417045e5885a) (q (ReplayFast.packedGroup 6 0x65432887b687e70d9c15580bb00ba018406a82d1124a2ffc52e82cd00d226bc4b98bab073a47dc0b68233073e1f9c2d1805b096216cc1f9887f113a28921f9c88f108606541f9865b1ff90e7e4a082a5106e060c3848eff197e007c1068f9502420e7c38a867913c50e7e424885707a2220442187b70a76036a168c0d500c20d9c3ee83410fca06141cf877d05a10e7e41b82bb060646ac11b893485a30aac02e83670fca390c26083d10f6e090430e82cd0a860974472418580ba390c12083670fca130413382d081ab187402e826706ce035472187e5098209040c282d196520c4c3be8d4e830b02ec0c2890d04ba17cc48d425d80ba390c12083670fca13041328d6c830b0174721824106ce1f9426082ab062a391c5ff88e504ca215a06ac69b00ba02ec1b382ab124a0e544e680d512821b6c37386d113c626744f581910312325432787b7163a33d40698f6681ab02ec02e8395139a0d9c155818f0622278c5ff8a5d0db21b14168899d13d616cc3f384bb096a035422285fd0e9a13aa06ac0bb00ba0e541558367031e278c4e6831114ba062c0c286c513d63254421889d0906035441f86d9133a004c34d8da919d2283c8fb825d03d50e5679085f3239e278a168c18f1aea278c3628c9513d5018641b852105a218741ca80bb0076017413383671c861f9438484c1048201844e685b51a9e307c0c787ab054a25021cac4d900ba099c05d83671c861f94260824100c20e7c29f8395123616d46a78857031e09921cac05d1c8609041b387e509820aac18a8bff072a23921cfc05d1c8609041b387e509821f74155841b062a391c5ff89a5072b333c54e40618e12310403042d18a4220dc72187090eb61e9211bc2a5186a0fbc1ca815d197e00fc00f8f1e82ef148462187ad188a3b843c2405d85560d9c16882671c861f94260810700ba196c6a782ab06ce0b443f281071c862e3c0b780bb046e36ac1a6812d008a05dc2d791f501b621fc455855513f20e741cf455585560d9c3f28dab02ee47d42dc853f072e08c402e83ff171e1f7418989350db60d2c2aa891d08363ea48c582f7007d15561cb85550a7e46e21a5c313126a0c242b7417785560d9c1688e43046e0d3402280d11b5604b41cb805d0fca041c38483ff00b62e3c3ee817706260c2418a893500de21ac43d80db0b0629d41a5856f92d619848d5434b8696245c0a08555854a13c641b89d086971b6c1a086790cee066c216911714de027448e8c1f106e0d2a0bbc2ab06ce0b447218237069a01146d587e5020e2e3c0b780bb13f226bc1ce817700de21b4454839f8b560c6a0bbc3ff1c861c2402e80bb16e20aac6d5816f13f20e744b9839f06ce0b4411b834d008a0344096817700b62e3c18180a70622007c4a084f10db61f0c0cd86771e3e27ac21687b70cae1954507911709b2027401f417780ba0aac1b382d10fca041c2d18e4309821c241ff805b171e099c05d8543009205dc11b8dab069a04b42c380db10fe21ec43788e100de17140538315062218744d789cd128217cc6bd8abd0b0105de32d8df680bb0aac1b382d10fca041c5c780bb00ba150c02481770aaa01ba234c8491102168c068858711ca036c4e6861d0242166c70e81fc82ef0d9c3f28e43098205bc155886b10e221ec4248db5046e36ac4f3834d0742161c06d405d85560d9c16887e5020e390c2608b8f01761edc0bb831500ba278c714920c82ef0aac3db8e4306ce0b443f2810709822e3c133816f01760aec23489e313ce353c89182371b561f0c1a689df008a195c32a8845108e2204438889f02ee3a04037446986ce1f940838e4309820aac6da8d391092216c4408871113e156424185af0add0ffe4de826781760d9c1558e430fca36fc26084690a7e0ffc2da8267171e0b44424885b10e2227c2ac8555862a26fa133c3ff06ce05bc3b98dbf0fca390c26085b510b6227c133858711220aac3db85850a8a270a1ffc4690a7e0d9c0b787e51c8613046df82bb07fe15540f083131a221df430e88e48aab0ffc3018e430e160d9c3f28dbf12a10ffe1a082bb017605bc3b98e430e121c2c1b387e50b4611a429f84c11b7e0aac4e689e3217a2d3c5a586790aaa060c6bd82d1020e212442d88e510e2227c30e83ff0ab111a605d893702de1dcc4d786ed10e621ec79a89f908d20d9c3f28e430556151444582d10a86018c2b787b702ee0d2249bc46902de1dcc721870b1b7e0d9c3f28603126e26cc2a28951911603f487a826702da39e444e488b9c861c2c1b387e5098236fc155884910b60f444408891113e1edc0ca8267009e222a49bc6031c861c2c1b387e5098236fc1558f350dda216c43d88731122099c2b782cd06260654000888b82da31922b7cf3506ce1f9472182ab0a86018c3db80db025a15ba301c36702de1f9472184c11b7e0aac15d8b8f05a20c54083884910b6215c4408871113e15642a180630f6e15bc0bb90db0f863a444f74177873e0e840bb86028adf47dc56989c902ed11a61b380bb02de1dcc3f28e43098236fc15585831d0216d45ea89b31092216c42b8871113e15141328b8f05a20c542ac426586ce1f942da8e4309820aac2348264853336448fb426786ce0aac1a490f504ce3642132c3d10f6d05be05d89bf04ca15bc1b382990f7e26f404389b506ce36fc3f2877d0556) (ReplayFast.packedGroup 6 0xbfc12d802d0962148c1a7883701f620342f88e19054e1ad419682bb18a20d041ba89c107ce008c1cb880117c103ee1a7883705fe096c25880c912ce0aec2d185d901f63142244c9350d7e26f2011c023138503ee1a089c31382008e3f089a30fca26d44de9019187a03ec0118d8e869f0bfc12d802d0192059404b832d069e38041ba8c50869f0cb406482ff04b6148c1a785f3161e131c26a857302ca4214325802d0a3a3aec244875718e219160068ff68a3b0cb417f825b0a462c3c0b285730c96131c26a86ff183e1e3c0a483ee869f0cb439b82ff04b6148c0b285730c962c3c26a87c706ea0fac1d8803f09fe2e743e2425b8ae6297c7a880c902ca096c76985ed2401096e1968c5123a6268c4da89bd1382061679389b8819318744b3858d01920d3c7978b8b1ccd03260b281850ae6096c04b858d12ce187436a90f914be2c943be803f0a3a1914885832d23a603243f3859521fe11443b490c48fcf20ac865807481930b8c06491c300ae0d723beca5f0242290c1a7c97d0b060ac44e18e3f073a39ca12dc18512ce16340b285730daa18744e1832d14be1df412d858312fa0ac41a3c39d1cce39ca095c347069e03ec095418592ce17c43028609007e1f9c6f189fb18da262c1ba81848fcf0cb43028609007e1cdc0b285f112ce1f1c4e18c6d0ffa1d043f3836114be0dd43f18fad1dc630923f3c97d0efb0ebc3a6c35704e20f9a39bc57302ca14a47ab8ed285ff15cc17f46e9903a04fc3f9815f1d7a180a36ac5230b9219122c6d03b0b191ad60418f51070e412a332c82302ca1b54574460387e2094470045f38ae6059441b8ed3211a3d5c1f58df12172052430d45ab83520b6a17fc165012e0cb441782ff1bbd163604b89348b0f059461b45858ada020c7a88a5f0abf10bc2af456f91f6192a06ed15f01ba047a2acc6bd1629153e09e8567104e312a211c831027a171c2b3852908461e0a011c5fd0bfe3c6474082430b5e14d450688b70ab2008c08280fb0a9e3bc42c6455990fa14d47a44555934616944db45439952445a278c97b13163a044bf40df845a089407480df094600ba275c6e71dfd131650b89668983170465344b59b3a0062234c83707da1eb40ae846889070dec59a44698a4200fa222c5d91bf1106e3738529172a37c451e8cbf054a1d8c01f815d17363b8432443f3854a0fca1ffc73714f50fce19b8f9687af038c01743d18ad2412c0408c82873f0cdc6b343958c760fb218fc31f23210d360d382d086972a24324433d89aa2d8c3ff431b8db62aea188c0831ee6068c82542ff9d2a3b4a168c38b214d0a661ec86dc84cf01a45774265884a156a12ec71f1bf509062858f931c621c9c33b827f1cf613148748ba5245508de6e5828c846745ec76b41d3865a3b9a0cbc255070e0b6a0c2c22b075e0d5a0b7c05906ba092c528416d80b23b8c55e41158aca2a9207ec02f1ff62a8a06dc0e70da5035608a8678817719dc33c8435033606940e9802e80c31ba419e83d7003601dc0cb802e80bb0bfc5c8404f86c24182024c16f0092270a026c5651da50126133804d009201741b38e430fca09042608061017647dc0b68d551c860d9c3f284c100ba090442b82ab07a2099402787b68177017472183670fca13041208049009a018442488ad10e202ec05382ab073a16ac1e8831b059a1edc2a18bda80c302ec13389f106ce1f7415582bb068203d42df80fd0efa27641a48303106e05941cb8ff4809b01241b382ab0fca0ffc02685bf01fa1df40c28349126a0e5c152834b09e226da026ce4306ce1f94260805d04820aac424888100c201340f083d10f6e0974027800102da0d1c1a683a101b5013e02e8e4304820d9c3f284c110b6227c42488810556120c02780db006204b414c406180ba390c1b387e50982090442983ff00920aac30e883702ca06141e887b7126a2a6c1cb91f715a605b42c38cfb11c9012613380bb06ce0aac02489f11246151412e83151c8e08ca024c06101aa01340f0804904ba0d9c3ee87e5028214fc168891a809301740c182370b0603541b380610fca390c02e8049213e199418885b9159a2472188c367122e0b4618a823394ba08ca024c0611c86160c06a804d03c20d9c3f284c100ba0904155853f05a246ac166877d1092216c1e88871113e1edc2ac804904650b4629f80bb00c2390c38483670fca168c46f80d5009a17cc2c182a500ba060c191820b0396010448c82339c860d9c3f284c100ba090413382ab062a2ffc424885b11ca353c440889f0312120c60080da81ab02ec0308e4306ce1f9426085a300ba0904384818302de0aac64b89d90b060e546ab8c09135e216c44f80d512820f4415287b7046625cc19182130416007c0e58d7d13c6062446f8483008211a2119c05d1c860d9c3f284c10482212444080bb05760d045d5804f01b61ad463640d585760784688406180ba099c05d8367055603541688061124a060c0c789e31a660c4452e8bff04662d643f385b3139a08de38f8e7c8467063c4f1818b0c3a060c6ba823311ca353c3f34233992a348c4f5406181760b4449280d500c21f7415d8341128208dc4b98307046508de41b8323046d08ce16880bb124a0d9c15582cd00d229745ff80d500c2187402e897317560e748fb816d04660e7c3f383f310ae239444788430b0e)))) (q (q (ReplayFast.packedGroup 6 0x1eec02c83030fa20ce419d806113761eec1ec893519b206ec47e89911232004c79187bb01a9016602c80618bb6147202cc05903c220d42b387bd0f760f64010839913760f643ed869b00aa33643dc89c3037645644da89bd132224642ff8743061601843438bc50ffe0e8c0ff808f0d05018666c81bb0d15016649a8567106a1f6c3dc85db0f761b7c87f40558f7604f402a8d9705fe016405d816f00c203cc38c8db280c302ec02a80590f760bfc727813d0ace365c2a787b909a61cfc12b80610ee21bdc141922117f5018602a80590f76153c05d813d1b2e134c39f825104ae1ee40b7819f0bce159c17f89c30f7a1d4462f8061163629fc36985f103ad067e3dd813d0ace365c6278333033e134c5ad8ef2833f1eec09e856719c62d1a0b7c05500b21eec17f8e4f027a159c6cb85e70f7205bc627819f11be03cc00784a5005e067463e419f89a600bc12b8255065e0b6a0b7c0bb00aa01643dd82ff1c9e04f46cb85e70a9e1ee44e18fbf0bd625f476c803f045642540cf84d3005e095c0b792211f6e0a0c62d419f8f760bfc727813d1db23c3c01f40bb80aa01643dd82ff1c9e04f46cb85e70f72270c3de81d90c3210d405d8e7d15ea23e46f487010ee23bac8db897c80b31eec09e85671b2e0bfc02c81d90c3235cc21a8a3301762bd411940598f7604f42b3805904ee1b9468a84230666242a02cc05922a6397202cc7bb027a365c17f8e4f1c12159c00e8a1b121636cc6278263183e31da02ac7bb027a01642b5820307b21ee47f6819f040a34444be9025048a157402a86d316361b8c3fa42458f7604f402c856b0406067c3dc82051a2225f48128a4324420ebc01f8397138640445bb847c840b3fb43dd813d00b20f643dc84f121fd080e2e78aa2833f1ee47f687bb027a01641ec856b065e39c487f405d927a24ec22f893e80b301743dd813d00b239f40cf901111be3a3c77784a5005e080c04281a10a8632a405f8f7884071eec09e805d00b2067c8088e8f1dde129446f8e7d08f600bc3dc81ab1f56239c0738e8516b9067e02e80591cfa1ee40d281a9048e067c1298a2b04063eaa02ec7bb027a1ee43de805d04b21d6c22c8205005a1c94295825f1dde43f4382916712fa09fc5dd8249048a12040108d11189a0b8477d8907001d120637287af0f9a082a12fc05d04b2307c3a087b913861bf412f80ed16fa0d7a12fc2590e8233643dc8f6b1385081602e8259183e1eec09e8cd90f72270c8088263094a1bf4274802f040a42542f8867084b301743dd813d04be148c808855f1dde166437f8259090231d22afc05d0a46424c3dd813d202233643dc89c304be25f41ce8db309d21e540408a891b4d148e39289030e0230a412287ab0f921ea212fc7bb027a097c5188afb2126039c2cf86d3023213a202ec05d0a3b1eec3dc90fe80ab1eec09e87b90a3a00b42528ff9207a03cc7778c6b09f6134c52b85611426015228ec7b90f7623cc1d783b1007e42bc25591c080bb1eec09e82d50ba201743e590551b6603cc2cf872f15fd13c63668ea106720a943ae856b0c2113a62b0855d0ad636ca240c00d1d8511ee73b81a5033602fc2cb802f22be445a119c8f904650bde33b8435085a08ce3dd8d290e020bfc60f8233234e0bda1a7c6d7158a2a5217cc8330dc60cbc3dc89c31db644b452f802f100244f408982f885ff171c09e42359a7a33bc49d41679b6226220a0c02902cd03ee35689e881a30ac4025c53516f500de1588a1718da0e746698e3f1cce13a465d80370096227c11a4023812e0cb401180870b0a03441c582ff0dd103462c689670046161404b832d014e117406880fb019205041cb83bb077a00fc4be8c9b036640548714141814e021c40d836110421dcc0a083eb07d205340ac829d007e1d8c40b85f11382189c4d380c3138903264108087065a0dd454383b301922d4c0ac800b00120d2603a82dc81f7021c24080fb069109c61388b9e8693021c0a0848b057627044d189b5136e152c7408d05020a1dbc80c42158fca1dbc72840fb90360ac40a0848b13821f846e0836b0e22268c01388c9069d03462c28097065a05942b988230cca03441b08a5f0a461a742d180fa81a3021c70080e50c060fac2f691391be2191a064c3750ed9008e064802315ba0e1c7a840238192008c4b3858d012e0cb405389c3042a1174278836114be0dd425280d113461f9423d82b1131503462d1906905620e7463683490be203442ce44f19346117486a8f9f08f726dc71f8e671a5a217c4318a0d118221dc49a89c11e9e0d3c29c8d4901263c721a7c5491c7634fc25f841e842b16344b380c913860e2c5d4813f0b461fac51c834f13460e2c2c1832d1f3e399c71f897d073a285c6698aa10e8221643808881042a04aa1a7cccd044a06745158202827f0e2c8008bf48193008c4b380c90b0a213c4e18773014e0d3c4169001027d0d3e64e814110020e944e0825b134e33e44e2425b96d2295454940fb8fca2702064c02312ce03241c38f51065a096c07d824d15a903260118967012e032412d80fb06ea0a9c1d78ea481f73274196848b01f60e2c12d8ae700b601fc1a78bf50b4626dc2a58e5b13490d3e4ee847b101d096e64e8a8081f71f1c41c89c318da20041cb83e906c20dd427840c98ada020c2af92008047259c04b81650192) (q (ReplayFast.packedGroup 6 0x2ef21ccc81f053a1e245de434387760ef41a1803f02c60f542908c1b08750d0e1dd83bd007e14843b18df1103e19241c983431ff6177460d8d8887270eec1de803f07963b8421d434387760ef401f87630a42207c6f88649068627b41d9898507721ee44f58393127a2a0c152922912ae46ac6ac4393877225bc1d987b913d60c341cb8ec8870f0a8c607438385522f621c0c5290aca472c6f88cd50c960a8c0ae8cab007d0d7e36c84330aca14a41a88493034a00721a8c5651ff635da1a7c31d0a4e148461a8c0a868743445d1433b854a48a2176c3e70f360faa021c04305d9046e08d864c82b7056c04d80cc84f7327c1ac835d044a09ea19cc5f510022da47ba858b025a2b7a07cc94b00d2245206cc04501f2036219aca7716da10c452f43338486353a13cce290cd5076e20e866a82ff09e40bf417b82f6076a198c06314510cbe614870286530ef41a140db8716330c06d832921422e94112903907020f4c3f78ae68653330c3938a1f0e5a322c0428c5907a63a0c8e18efc81b7174406d8bf481e740a454589bd138626ec4c88f61136e1d0c79d8a8b137e2dbc4da85d10ab21c2441284a501e502ce04080b286270e2c22d87f6857326fc4de86b11371091e393850b0cee10d42168a7b104a34a46758247174909361898e2681670cdc059420f938226e44de90ff05fa2eca0e7c4510a3e1242065c01b0652032c01f81cf041e00bc2178493099a156a108c09b0571032e00d8329065e00bc2778425041e072c53780ca841f083c1268210865f10bc28c849286171d0c52c430796922ef2182d0b70a42149c71c803e85ff1d2450642f997be21020fec03d007207f217bc11b07260b72063c15b1f8a031a179c63d0c7e039216ac02711910a660a48fb884a7094c24b4277810a31ba131cf0508b1097e0cc8e8684b3003c2ae4253916e2832127c0830662069c16f424585e642a2119cc59065610d45104215810a386a109c085219a00ba102c1a70dc235f2101c6d91af907fe040811e83d31d0c6e5877a83bf00f41918c3515ad062e0c5836d1d6107660cc8e8c83630dfc47b413d82122392061c253033a0c841a440bd9942250405e8972817706846664059903a0ecc60a40558f7201544e18059193a1eec4dd91550176029c09e89c100b2015428289b50ee6454c06183350362253a061c0c3134506c605d80a70f7626ec66c8d830fea3a8436b8935060a26e205dc0bb129e06c409e87b900b226dc02a85050f7632744de90ff1672342414c8990836302ec4a7832f027a27043dc805900aa141464e87bb036207642b5848b13460be43608b2e83b306c405d894f065e04f44e087b91386016402a85050f7632742bd85df069e1f843f2870906c213c416d91c317061ff20d8c8330176253c197813d13821ee44e1805900aa141464e8ea10fb61b5c3fe87410fc21f94384836115da1c0205dc919027a1ee402c89b700aa1eec4dd89b5057606c467f89a307b215ac05d90fe83631ee44e18055136a01644db813d138233646b8897d12320aec28287bb137632744c88b39137a1ff43a091b5146206c475081ab126a28cc0098383137106c63dc89c300aa01644db813d19b232743dd89bb0a0a24644c887fd0e822ce44de83070f961f3c2bd84f119ce24d414381bb00261abc0f5419f9caa210a0b7c223005d04f60b782d50f72270c3dd90c1027905be4148cd90f72270c1cb839d182a25f209ec7b900aa016464e8805138503be5f189aa8117178c5d28a7b0e7a1fca02ccde300aa03bc0b7808b03c200847248059027a270424589b5129e246406ac5af160d022e0b781e101de1ee402a883500b215c406a833b160605948a98bd30116121c587864b0bda386470082a71a4228141f7908f098e0d44382408b81aa454c0b2833b0ae205bc0f080ef106a01643de8acf1ba23da4045824f07de09c41af40d582de078402c87b90f76007406a86dd21fd03562b888350dc614a47518a1b01aa1e0c27d83e30c9505be02c89a300aa26d40b78719126905be077894f01de1ee43dd89c1126a05bc36f8b031d1624620b7c1b121fd03be0cf87b900b203bc0b7813d13821eec4dd80211c9201544da832f00b207643a08055136a16bc4c887e10fca1c241b086ff15ee43a48de89b883b316bc02c8cd90f72270c3f287ff142e0d841cb897d227a022450c419f8f720164077816f0042392409e82bb00aa122c66c89c30f7623f449a89bb138226d44de89190b5e1d0c6b48a1711e208520b7cd090f721eec0b78ea121fd05be68487b900b203bc3de87bb0f9e15d400f90ff065e20d41528a37042605ec85181df21a60a045f3413d80b2268a077c32f0e323a8c60c405980b2159c750816f00b204f436b87bb01de28cc47c82f682df04f402c8567189e0d3a09ec7bb1376016409e816f10622d0402a856719b22d1c197869b0dc6067c0dd81d9227a0b6c0c191c303d2245418581e7050e0fa41f883970276326c767835d12f907a602c813d065e076416d818319b2067c0dd8567168e1a6c4188b411232004c18581e883b3159c6278059106201543dc8a5f070e1114265806102ba0f748b4861a833f016409e893502df1b941998d14827b1eec4dd80590ace02ea06ac6e30a52286c5db84fd1c4902ee4dc894f19b23a84182893480c33fec58b802e80b3) (ReplayFast.packedGroup 6 0x109c46e458196722b442df85bd1b7e2da40948d808aff16644da457d8b3a26d22bcc5a1136914f65b884330ada318c562453b8d4a1a1a298c29d0f5102f6017807914c23bb40d6405580aa02f215cc05505710a4e02a82928a5f01545e7451b80aa146a233c05508cd141602a852e89f701548f644e780aa312220dc0550af10f5e02a8940879f01544ec43c980aa15f219fc055067d0ef602a8838877701544fb439980aa16021c9c0550afd0e1602a89ae870301544ad434380aa1f12178c0550de5083602a86f082cf01544ff40a58ab6102c8094087841a0cdc00f4031810e00c433840878eb220643908b2317ae29ea018c03102ce1d641d98c93010e270428287e50fc20d8438483d68063059c4db897d0f7e1f040528087136a1fe43b983430f6a14f429d8967138226ec4dc869f1792371453a87150486214c42a8867120220ec0df8bc51566139c844875305e2326c018830f01250d0e3df87c1014a259c15883d8843f306c82e4167903e087c1de88131f9a0e641e5816720660e020b3c81f043e0ef43ac88130f7e0d0c7e683990796168c87c83930a420ecc05287c10ff2123c0b383bb070a0f221e5c5210c862afc1e54385870a0e2460d416780aa059c5bd89e287930e5c80d8c872102152c02d83bb079e0f2416e8183161a42921e7c983123e25b4298893a87772e4c5bd89b8873301541c9821f0f7e3f342908759103e204c1d980a50f821fe437887a50f5a07d460d83cf157e23b47fd8b9309f50e4e02a821f1f9a148440f881308360a946558c1b0e4a058c55f864b07263fec19d857e843f029440f8de30eb21efc3e086ab0c8e2ef4471829d07da0eec37f8c770e123b841cc83891d6a2e4c2c9840b043e19c22c9c7f90b250eee40f8759177a1aac471829d07da182c32380a50f7e1f0404387f91d7e0eec60d8ee107123ad45c985938ac213ea1ddc29d0c1a1fe48e590d9077618b45c9855b09f7123c1ecc6c10f6d02963ac80870e3e199437f80a5103e1a241ec86ab177a13dc30691cb1d7e0eec62b43d98eb2029440f83d90e3e1bfc27d8f45102618c487440a5814a0f6633287590e3e3d9437f80df010e0ecc4108689150e1aac2c98616814b029433d86710eb21c7c37f8665010e0f6436286db0d561f041cb8c8721c50f6638f83d8814b1d6438f86ff0cca021c05286d907b319e476588f4814b1d6438f86ff0cca30a43c987590e3e1bfc614867b0cca1b6c01086ab10421f048e583d91b1242943d5817d045e0f5433e80a5019a43a42ab80c48cf71d6438f86ff0cca021c27b81fd1d7e3502338c055137d199638f9134895312a43804647903e0c1a1dfcf05007d03ae11583bf01d518fe2a4854b00ce387a31ec56d1fd518de2fc8cca8c332f44647461189aa2c5a1bfc501007d04961bf81248be7063c717824d0596041417d45ed90aa3c6a023cf4d1c09010e02380428bcf385472c8f0c8bbf0c8470a8e591c1500de55082b1006e000465d45db8d7e07b22cbc7b11c6903060608af908262b1a2c6c7f70b172bf41ab457b855e210a019c5fb00661ff22bac18f04c115c66478d7e8ad70fac1f3882d04e105c60b8812a856f1a1c3458655088d035e20c864f0d3e14445829013031e06440c482b708da0fd468580d68acf20743938a7114f6293c2188d5e8abf2ccc146408b903a022c40e8a72838315b40e043538e8a0d4a287c50f1ad5153e1d18f288a870da409d452b86ea0b8416e832b0359148e1c58b348a3f367c3eb451d9b6a063c42987a31c52420a28cc17d1a39099636184bb1ba9070613281c084b3099412c431b854a0c6a28bc2a91c7d0f5e1eb835689f714a436c87a487af0f5c37f44a981be1bfa1ebc35901bf08ac11280df007e127c25483d6877720dc2908527007e297c39883bb053a18da278c2a506560fa2276c30502c6306a0aac0b902a90cd6195833489d30c7461a83e7198e04e401c83010f8605ea265ca9104b113260b28569088a297c7a8448b9bb22ab2243c8550a2d08463278ac10fad032e2b680b30196056410842c58cd20b143f14481854a3b9a159cf5905660baa17ac1051ca109ce5de8b9b224105b619b8073018902de05b86c9157a05b470d87270e1209ca05bc6c9157a1c7c21988990dee02da139cc8d22be09cc7c440b782da1b24219867b089e02dc0f8869884e7168c886416d8d922af438f86c9157a1c9c3648feb0ada007405b856b20da10cc5f4867b157a12040d087bf18de1ca441c80850ac23b8408b811105ba445c139816d0f8609c461880a284e70bd4838827307d902de83684330d922af405b889909da453a240c6c91fd615b400e843317d219ec5318cdf11f200340b6c6c91fd615ac8368433157a05b4240869908a21322240c769229e1a4c246447d8e0a1c0475b84f91f2911ee0cd86cb1f7507062ad855d085e4582063c01b041a07040e6803f00ee031a22dc7d51a5a2b7a12dc7d504b510ee15284c318b1108e2d48b38883b2ce44b143ff94aa18943f087e51aba12ec80c4003800638f209dc4bf1a9d02662908527106e434c52f8a830276058c557809887b30ef435543cb9836307c3d28d8912110ee60b2832106ea0eb41f588370fd10e661a18399103e0fb41ff8343103e0e641f68ee107721d944f68c1b16920e244c2804912ad0ee640f8df10f0a))) (q (ReplayFast.packedGroup 6 0x14d406c45398d0e1fda29bc5390a6e214c75588cb19f6299c0db40d98a9603646c747f19a921eda342ca11181909262e68684823b1c9c3f88a71023a1c0437f8249170d0b9e06b8ab10c9e17ec2fc87ff06be0b9c13582ab15bd207e6c98b6e90371c9c38086ff11f243a4686475999fe1d643134819958617542e68fee902f105420686df10a5204e4dc880f8d3e26ea2d8c5350b6244fa406c4a109ad201629a8ecc8feb38fc81047eb930a17ac4ab41c38c8e1faa0b9c17303851fce3db82c314cd1aae32d840b081a34344328183000205d435547ef81ce00ba3f6c5c9007d1fae6ed877e8ea3287c3a847e98b6223c23f3c787174a1c9c3fb83611dba10d42b0805b00dd15ee156857a89eb13d425747db80b609323e8c4ad04591f3e40083970b191f364e986b713291f2e252873d0b3d1be658d835c86ff1be4115837e8f9336dc2bf472d9a0e12ba2f1c5e30e5a15723e3c7fd094f17d44db4127894e049a3e2ca85136d1ef6265802e8e5b129433d4725894a167a37bc3990ab911fe250800e888b05942b4844488e32dac34e8435174a42aa1b2c2ab059a0d9417d8c011bb2391442f406f8cfa060c1694043808601ba08cc02f174a157408c87f687c30e2c7a840e1950a17440708a7b100217c4342422d884a22620eac59f14a60d6a086c5d10fee2fd439680e70d5213dc73683e081c3200454285d10be215fc2cd80e10ba22fd46758c6881c317443fb859b0afe2fd439784ab095a1bdc070810d0bae2bfc01f856108e211fc86181d50d31042e2908c7914ae08b4085837909ee381c324400d801a31e452b802b095d18ee66e89da823700bc90082dd0726046a1eac16307aa46a21f8c4e10dba297c15187250c760fc2105c20904161b9c00f47bba062003a3dcc27f0cf60b8a3cfc4a50e091e6e2548a188e330dd43788e9f1cda1c623cac4ad0dfd1e4e27983048f1f12948cb47899a0e39b2317cd070f09050e37884a51fee167c2bf81430c5d1e1611290fd1cda16548f34783895639b23bec5b71b3615423b8cc3d15c1066e0cd81cd04151db60e690228ecb0a7c1bb8bfc83f705940a68e6d0ec60ddc0fd476382ca1b743b184a5204a01cc0174763a2a200fc2e4857e829b12ac309814c8ec300d4300475d9d3e3d9437f84ab095a1294736803f204a2fc217fc74b05fd1d6e61e8c0305fe1ff23accc3d18061ff43a48b648de31da437847518ea21bfa23dc1650ae611ea3a9c6ff14621d46252802e8e8b2cc437f473d81da307c254455f8a22157c35347378ffa2cac31246678cce19b4329823f22350a363a5828c8e63057c2ea807381ce327c08f8073095a167a0c9c23b108208dc58e84171146194c0c9866c8b2714442ac87810e962d442df85bd108208ec3f1447b803630ec5aa847b22ea113c2c947198d9a00fa0a3c1470b350bb6562815f06f20bb2381c04912f91bf6675857f094a29ea2b8c0e70b35053636e8642824f171c2bf4103872e144435b86f316722b440a68103024e0f9c14387810efe1c3c386874b0ae11bce2fd85f90ff61dfc5998dcb175e08da12dc5f50b52096a342c4a50afd13961c780b486bf1d0c35286850f6e2cfc29b853909ca17ec1af46f189561bfa354c0e70b3d0f5e35486a507ad1ba62668b808dcb19c418a89188c7b1b8431e46e38c0a166a36fcedf158d1b762708517005d13f624884fd1e111b5e0ae875e89f320dc29084f9157e3c5a18dc83706350a0614e82810f5509f614e827d0f551b5607685c90b351b4e29085c70c911b3607683588d870cfc1f546b58db620dc152815d1576303a357cedb225a41022ccc6790cee23e458c84d10fda381c2f44515884e02d40b6c15f02d9021e15280870a290a6e365876103a20a6c34c87a90b3219da355cf5b19ae024a351c42d0ced1a763658c328d0f175434346898bea0ffa292c5251da91a1e2e6802e8013002c00480748d071fcc3f885cd14f519ee2bf914d0b3d154e67a885684bf137c12f43c38aa624fc361899a87770eec493435f888e2334468883f037a212a101c20307862b145b8420386be0d4439a82028ccb19dc33e86e111f1159e02c85668c970c544be8049124d191e3bd84bb0efd190e2e38291895615fa11bc237052106de35181b68c370ab45b945478f66151a23bc53508ed12a67b284a88c1f20743074613805229122c1c5830c3517a62c185e88013160c004400b8b06002a257c583095d18262c186128b3f167c4da459b8b3626d2302cb091369175e65489b48b2316444da44a7894e26d22e7c5cf1369174e2e989b48bab175c4da45958b2a26d2070c0e11369039e07389b481db03b44da45d18ba226d2250c4a1136917362ea89b48b9318244da45c78c0a26d228bc5cd136913862e489b4899b171c4da44ab895626d224ec49d136912b625689b4894b12944da433d899a0cf20dbc005036d0c261848516899f16bc270443b8dce10ea0ebc34103ad0eee26783ba8c6341d433840fd8aca03f21cdc6db073518b634f8a648bcf1b0c68f44418d521102190c3210bcd02ce2b680b2839f1b3c0e7461790462e6a307c38b0f3d0f0e2b683c28c1b1b848a541618ad2058206fc22d01bd122624486708c171cac50a43cf8062270a1c2cba707090eae1d583ce8b43183c338459da0d60f3a1c0ca03070116662018e2c8b27) (q (ReplayFast.packedGroup 6 0x2b0466783a11e0e1c347ac4037802e22fc58d88bf075a0dec5e19039174a1f0c5fa856101e610940714017937a26e4050806300461ac400b80a7021a00dc1f08e4500d625844b289631bb2300420c8511141a217c236884d002a1acc0f18d0b1a8501ae086801700c6028401183e11c8a00dc35880a706e60c346018c3d10be213400a806b1a06285c3a080ff062624d207fc6c71592266201bc10d0142018c01186b1002e029c1f08e45006e25844b289631bb2300420c8511141a217c236884d002a1acc6858bef0aa218ac07f82fa806f008c72280a706e6300c61e8191141a04fc2d18187073a00dc50b418792f625e46a18a41030e35220c8c6b11c8a300c61e8a0d10be218c43e884d112a05c400a806b92f62b244bc40639bc6005c2d086b1136e07b40318961128e25946938dd9180239145008d3706c606445c7406383da378c05080a7002e16845c986b1136e1f7420e8d111f66441c49789491d621c6c3e98cad00d61edc03188b4883b378c00b85a1172626dc0f6837303c21ac47228c3d1cce217c5068863116221f444a81711292129c4bd43738bea2a1463680d909b507b66f18017136e038420e8966802f005c4de41c187ee26b2081c5110de5005e00b896d0142378c11689d30682040c06c89a28207378c4e987c70e961d2460181c0802f0284081801703da168200bc103014207b400b896683db40046668a1f23861e2472540179bc6028408181ed0682029c1b981d7098a15c43588e45187a300c00b885f141a1a1445884a68ae3287c85086f10b9a1e1401744c586f61cc2253c2a91402352403587b7059a35321b9c341014e40bc06c8c3d1806070400bc933002e25320e0ca85072e17d48da837b014e1f3c2c58a1f0e5e03d40e08b6515a226420f6c6b10682029c3ee896b127207b44a982a9031e005c3a48aa90ef21c3457541ed9272008c09f80db199a26542d18f4b134d005e61e86b10fba0aa45a2818f049a217c758810511620dcc11d82fb004a07b43c08d1708ca005a081c967045a0d04050810d01b2040c4d140d98bea0362081c33703c20dec05381d701c217d408187cf143e02cc4c8410d9bc626da050c9bd1372259c0868c871bc6028425389b712fa13147c38cd305620e74600803705fe268c04789351a9a06d43f840d98b4a300c3ad887d01b1129e6f180a1136e038420ec39d12f90ae629a85a51cb502866f180a1057210742538570883b043415c862f021a0ae420e896d12ca251c488892d00d209343e4cb890f660fd61fa8e2e883b043415c894f1372268c49a8a6912310ae60508de3094e075a050c10d014210742b882b90c5f27844b8893f135a256453489228ae30dec40c814b0baa1734017822520720d741e98e128573378c050810d190e0a4c2b8862f0572246449a894f14d226e2317cc8712da25944a38911125a01a40c79137049a3aa43d18f0b0f66365470f45f393be1d0c82342b9900626a44a68933122e475415487a31cce391415c875a8ae3274c4b589a7123a254c5348938883b04346f180a1068246d44008397096e18bc20e89ac896f286481c80890a551076643902f16d220043178571135225944a68933122e47543ad83a505521e8c15cc85f1a9a17ca050c0a11379075e2e8814a8143378c06d810d052614fc1bd87cf0e12028422e89b712ce1d6c49a88c3129e26e40c78d17096e2eb2086c9bd03ae043415c8de3094e1072363c96512f6340c4d5435b82e60d7a0b8cd031f0e334c158839d02e10d1e4b589811a0627520ebcde3057204341ad897d098a075c3a08312821b0ae41958de3021a2b9c0448a19072e1f1411642b9821a378c2d081e10f922e4c1ad8347137a25f46ec84c5180239143a18863112a1b1c4a789b90572259c3fd89a308f228040e242e79306261c4a489850e860b9a2b8c9a70a6a15c23e4c10d1bc60d044d1862f04591e1e148859b01da00fa317c5350ae216942fa87d504a603643fe887d05fd15c62d089d312d624744a98a4d055214ce71b8b3c883b25f426287410e8626ec189c32b07160c4c2ea91710ea1100e64c8c6d08390dfe2628b6103ad0d1e4eb896b068e2602116c14b0baa173450f802f044a18ba0a5c37b0fee2fd435484ab0df639b4726410d829617440868de3045a16845c9840312ce25f41bf8346845b0c4c1a1414b821a378c1ad410d86f6052c2e8810d0ae22fd20a5cde302961f1c3e28741072e0d0c1bd8c930b162fd4726835901be08b4071440392e2275c4c3837f873a03820a5cde3073202841ad85d102950d6e3e387c50ff61b1a0a5c55b022715746d9867a8143378c1cc837b0f921f1c3e286090e820e5c3c3858b0b1a2bfc2ad855d17ea1844761835b1b66044c29984030142052c1bf47c986f6174408687c8905f450449a482b87163dc223dc33708f51a164ab89471bae354c29d8a79167e04d4342426d92e2256476689e880c710641368b7500c638a2166c7dd00c61f4c166823f06e50e0e29a89a2868f37641a340b98bee02e4313409390ea28340498382833f32540cf45978662165c16745b781de1eda1fbc5a504a717d429a87d509c616dc2a4858916d2356c1fb82528537097414d817c905309242cd85d5005d209e327869f1eea280473787b6904b17c42fd859b196e3c522dbc5b715b101b65bc806c81b3) (ReplayFast.packedGroup 6 0x54639386c90c0e142c2058183197a38320a3c92f0d7e2524034865b0fba206c4bc874104ce14442ac877d02a22ccc38e414180d60c8c3e181410dc2142c0d280b38d0e02ca0a0c7270d06007c08b8ceb027f1a1c2ea85cd03f243a421b86ff232e3adc27f8f7b0af1045e53d838d07be1e7c2528d2f04fe082206dc0010e4e378c077801705ca045c68880db0bea1ff45b48801167e1d0422d881b0b4a374a08bc0010e4e005c09f86e10a1619dc0d28431084e139405a8ceb0222045c45f81df04fe05f4396413f802e1f0c6f180ef0aaa04fc2fa8b3f1672266209fc91d12a633f44d34119816e0e62077c01700021c9c050839101e623e4077879f0ba23242077c0010e4e02841c8801701e623e4380874116de03ba079cd0d08661f0c07940ef80020e44050882f1bc6254c2f587c713021d043f34017802e26f2070c001015b02841c8895921de075c3f380678e822dba00bc0e10716378c0008ceb002e1a1c0d483c4802f0004070838b19d6168c39380ad002e17d454287fd167e2ce41cb87410f3609041b991a50d92258a00bc00101c20e2c67585a30e4e378c0568017190e25ac48e8939134e167461e8535205e15242a5840b00be019c686818301de181c4ca83db190a2de4206828b036a289a077c96b200e275468781e714f22f1414583a50821038605680171bc63444000872701c203bc34385cd12fa03fe3c284ab0c2503be675814b06c22022070c0010e4e02b400b8de31a22036c2fa87fd0e82206c2d3869501b2364a06dcde3123a254c4d3898100d214d478a90a0815b00041c880170002378c39380ad01e610cc33287010e8231ac3e385d10df902b600082471bc61b241cc89b701c20e5c05681d70ba2178c64840ad87321c9c19f87c70e821c0437f88f91a1a179421a8a7b095e04642b5803b0281005e000882b1bc6000400b80ad027e08b406bc37f12f902b605087270d961a74056822d0d0e3e3c059c4e519d502b639385f50f8e0e0c3a086ff184a125453d82170b1102863938b4f08e203ca04fc99912c6340c4bc40538b42014c5c982a90d2a08b2029c00105960b3c1b0810519d6168c3438b6f0bea1a543ac8d92802f00046f1896b123a254c02980170755014e6f1896b055224740008727187a2d1400b834713aa343c3b2822d21422f148178c950b462e944318d35134d005e39386cb08e2142c50489a6800326f4000801700a626e200bc01705a240341c58de31cb233b450f8bf5013e470c050819d0e0a131c90040a1a38601d40d6802d0e0a17a4256409f8716005c72c8bf5143e0b448068de3064206642e680750392018e3a087c680a7005c000831d05a2403403187c3021a430c1cb813f014202240298f5d09be0c042ea8147013d014e8e18b9900a611f418040a1871602142e88bf480c7018c1a080170002403418e838b188e1f0c086813f015a022441485f1014102b61c580f3030e1eea031c01700020b446f18063238625f404ac3ad1c99018e16881830716311c0cc87c300c626044c2874316de18b4384853880c70eb406d84b6800326e400b8de3021a00040318d110f86078404a89bb0d82253c15580d706bd028659f89ba812b25347228dd91802218c467885f11421ac46c989ab01de1ff4477855f07fa3302000cde3002e0004086803700c634443e180f30ada02cc09f85d10bc629ec5fa40639bc6043400b897d006f0b941a083ad117e01ac7268b6f0bea182411580df0e821d2c3a4874310022b7c0908129007e2b4431489910a0626ec22885008003005c1728de3006e018c4e9891f12aa26a40348cdd000201ac4c14001862a01a42a28dd918022c441558e45141a217c4318e47167a2234426887706c606545178d0b0002154404a8415015901ae1d688bf2072393411580df01fd018e6f18037002e018c688806b01420dec1d688bf207239343e1822b01be03fc15c881e81ff03b4073803f143e00bc37f84ff049102864178fb3220e24bc4898949167a01a43e4406b8d6220bc48e8953134e24e4034818f049a1c6c3d983f5160d018e6f18017006e01ac050819108ba1f0c0f082e51c8a018c4be8dd91802218c44a80ff02e60c5415589210c9e0d7a0b9c9571bae0d7c0b98ab081ff245c18a894c80c7378c00b803700d63914050819108ba1f0c0f082e501fe17ec0f18dd910c6225403182e70556209c0f6892085cf354c4ab8dd706b6422a0f6c2ab1a4e01a472383631a75018e48b894d13562c4403141e385ce25ea07fc6b11c8a1f0c3fe8801167e354c6c980ff1b522484155806914023524299419180d61f0c0c885fb12fa253c4dd89a3123210046ec8315104d06463e187fd167e06446a98315124106463e187fd10022cfc6a98d9301fe24844cc806906ca388a050c37b045a0ae44d1406b83c21ac4172891d12a6269c18a8a010f862754687864f14f2422c59f8ac104d604d47834037937200dc372894e806f01ac01b801705ca378c0708e450322344449781e30fd644240508b3e83c71f0c00b419180d6038401b80170f86078407f89191bb2300435890bf0ffa253c37989bb162218620c3c5d1084a12b433d8560827f42fc5b740ff9c8a0b943e1898515622cfc13580a18bf62b7a035c037002e0b946f1891d1302254c18a854516220fec031cdd90d622f443278a791562))))) (q (q (q (ReplayFast.packedGroup 6 0x14d43f080ed8e1203863ab875c81b719442608596817f012c4a787b505520ab415780b51b6a3cd470f85490f86477a05ac0011b9d02ce00087b50f6602844e0404b809619c2050ca010f6e36d479a80a08097012c4d1406381ce306c39e404b9372012c4a78063012701bc4dd864f03ee3cd40598d39107a2642031c94f00c602d42b98529009601bc049869b017e406a06cca010165024e500809301b2193c05940d98ae614a449e86e7017f006c27e8a3c816b0c0c42e84810b0e3b8465f4063929e012c037880f0dca36d479a8a0101661ec43d9864f098238ec0318920816736d479a910f10a633ec3db80a1855e387c161866a809719c402589a281271ae40c78a011b6a3cd473287d310a6387c13c404b93720284037894f013e1d5c049883700960cec79b865e809736d411a804b1402130449a8991031e1aec2078330815b0c242ba892c814301bc04980a70ee633e4045409f8f861682031c06310a5024e049867080b30de402c4093934626e44a7806f123201a441b87571cfe022c375865f0e12388c4c8408b906e1d5c3678529176e30e40fa829d005e1b740b18abf0da61fb2037c0011381018e0348ea919f615342a387b70fb20ab41578e1e8003378c00040379cda00fc0ae83ea800319c401b8523000100de01b867080a7422451f404b926a063c38d403780a600c402984831f56024c0458037079e024a01bcde301262a2c01b852300961dcc031806f1345018e049882d00c5012e049809f105a1c84050874100961a0a050cde30e420a9441687ab09d630a4710409f86460dec1d68ae48097024c6f187c30a46027c5b7804b134d027e5458092812b1f044e14093800219c2045c82d0db62c7a025cb6f13a627541aa804a80df0fdc4e9895313aa20144b5406b82ba0edc1f740638d061ce455c868715e5016673683ec806f20b43ab87210cbd0006000881d00a60774029805900023d7c3078bb3006e17a43fc848f14da1c2439387bf05260f643d990fb030619a44dc40598002014c3078a6d065601640cb802e80b300040298f5f065623b2029c00100a6018c02c881d163e159c17840598002014c3e085a10116253c40e8a7100b210141b08b931781018e0008053103a1d9c08e405380021f044a7806313c225c4154805313d2193c00087f92052019e24787b680c700dc0298de3000226dc2d0894f17661fe42478059172616dc4dc89670b4a142451d8cff017226ec2b1809280a71efc0004037a0520002008c32d02be01fc0674007885a175a000c9c31bc600040038011071600dc80682d10bbe06840d480750e7633ac0e480630d0d00de003801100460cb41c580a70002378c67583910b4600dc2d58686806f005c2fa87d5029e2da43138d8f01ee094c2848b64802f269c29a8a4a8023004400b80011bc600dc0378fab1bc600040088017006e001c306868700d500de01b80170002019c01b8de30022005c000872700a61f0c09f806b8e4e1f0c6758a7b071a0e3c2528751232e3adc7078290802326f4000801700a600dc0038de300223eaa033c05310363e3c34682f080a71c9c0a586870b9a03fa008c3370022183437080b2802308b439386831f1e1b2c04f83470a22004408b8ceb0d0e069414f923d185e3cfa008c69b00220804134846c806f005c00085d1014233ac53d8435094a218200bcde3006e275c00b81c0806f005c029800100d604342fa8067012a2cfc0868de3006e1faa035c0171bc6014c688800100d6019c04a85f5167e25bc06c89aa812b1c9c36485a70c0e142c3b48431084e23e4257870480cf019c40d406b8b42000439380171bc6014c688896b12a616744c082a9187a40bc85085991cce217c431884b1162233c035845d0d9227548568d0f056d01ae1548de3134e14d43db800100d62652029c017000e000439380530f86025408685f516de2cfc6c98cdb1331025630686e100362e5c33b8515084e29ba029c0010e4e001c19b8017021a014c30686e100362e5c33b84e5016a14542138ceb02be3f142d18475070600fc6838e5b045d014e08685f500021c9c00b87fd0e821bfc8748d0d03f22dac0c180531aa501ae43b85b10a6a0aa4393834121420b342d1819f0d56152200bc0011bc601ac4eb8959002e2174056406b800201ac00b8de30e4e03cc47c80630e0101ae00b80011bc61c9c3e387c50e821fec1cb870111f2343421a843314f633ac2c685a31932344459c8978802f028400040078002005c035838b05a206a4003868719d5001e00389230002005c035834d127e0c5c806805b1bc6275c66e809480d7001c00b8001017e036c877806f00d5036e06d80bf002e050400040db9bc6001c4eb892312b20c5407040bf9bc6001c4eb892312b20c540008cff012b02b44d64007802e00046f180ef000e0d3480682d1063a02240d081a9012a1a1c3e1859f0b3613dc05f81fd186a432204ac01701de001c8068089117e000416881a903420c746f1838b0e4e33ac7fb82f7098e17a2037c8bf012a039c0768a8f21421a1c2ca821d044200fc302844d184d01ae45f809501ce23e454786790f860bc2003cde301de005c000865b0e4e036c0358141105e344488389491302244c49780690d7e352c0a3845d02a21fac3a1877d00de33ac2d1855114762c1c1fc800680df0d8453d843100dd) (ReplayFast.packedGroup 6 0x63c7178261081e1ec43d98e2900ce217a026c04b0a7e253c002861d08ba01bc4dc80378d6236fc603902f0e162d442d9885b10aa215c45288db118a144c5d68d610f02063c1464005800a051a019c6f11e8500164dc8033000a253c03789bd0f8601246da81070fc21f8c2d1836f006e3f8c429896718060c2442f8aa1072e25f4070872318361aa4073814a806f26dc026806f0096133429f87c312e20aa471f8b45000236d430e8049130e00dc3f087e3027a12c41b08681204201941cb91e90e7e1b345e181d50496416c30284ad0e0d0136037804b0f86056c266804d010e1adc4c84087899a013415286d10c3a14fc3f08db50fc60d84086813d0f6612f43368183010e06cc0e8896705d61d5c1cb8468806700cc4dc40378e120192019c001000a253c340804b0a7e00dc0c3829313e6444449f89d7031e36d40a78c0904c2214c42d88571202229446280331bba217c2fc87fd0e821d743848173175906465788bac830f00dc6888005129e1a04025853f00de36d408387e10fc6042408b86b7029e04f4429885b1202229449a818f1bba09840198173802636020a7cfe31cca24e208bc14f0fc61f840848db5126a063c73282d51759041e38487570eba25f201bc005129e00dc000804b000a133430e894f0a7e0a4c4f99111127e063c6da8e6500ca1c243f0810711c901963ae8e9f20b617243c340378096133429f80f7046a019402481170fc236d402488370c3a1f8c1b0813d096239944978757146200bc0b180e70da601cc7da9061067e00da08bc04b0e121d5c37f875d1b6624bc3e1856117261f6a032c001099a03dc01089432136267c2078065022e249c1dd8c850f4605cc7ac8d171bfe210c20b823b10ad045e0008837099a059408b8de50da625d42f885c91d6231b401f83611f6a262a0b9cc85047a09946784065800201944ba8eb1020a2b2a032c001099a045c0328927165a004c7594005800a26e20afc5f502bd00160028147879e27d2002c06f129e36d46038005028e05cc4eb87c30b5217d47f1897116d221545a28d2d141905ce15286d1028e1f1c3e287fb136e057e5e485a90e121cda0a3c049137a1b44152883712fa1d5c518814682b71b4438487571fad001600289b882a32f244e94005800a270a056ce651b6a301c424888110ae01240c7840f002615ec30d824d059633d4022c7df1cc100164a7804b015a01bc00282930d7208d40228bc9127101165af80f6800b1a0429f89350fc216d42d98db510ae231442d88a5112e214c42a818f1c5e001413087b11c522d145658a0d008a17f473440ad929e1a04025853f029e1f0c03780ad126a1c5c603871510b622941478857118a225c42a818f000a079c7588b45036a1f7c5068cf50bfa138a0a7c6b9126900160c78261051e079c0e380050c36194c64281da80cb000402d8065124e15a46f0413f906e1b3c07b85291b1a3fea083c10702120b4a06ccb510e161f8c08486b1205e16cc09f8b510b6630f438586b1047e08ec511877b0f621ecc3288e6701b2218c45b8d4d112a125c68d82eb05de1fec662414b8df6479a026c04d0dae28f20a3c4c30f5a00bc0a0c52100b3058c02c413f90aa394444982b1073a3e1c71f82b3038904060809018804b0424385810d0f66194c73380d910fa226c45988d50b8a009410c8371073a04ac6694129873a399c3fa40f3802603ca08ecb510e161f8c084902f1bea0bf42d98e510d6208fc145866d0f02176c2328dae822f20dc19281650ad23a24369815b007d043608486691e6208fc47240f78d9e15942c39173003a1d7c0e78d99176d03ce42a8857110a21bc5a6807081db14a436787a48097012c33840db8552399c61e80d9941a0bfc5548d60816714d40cf40a18d4e0ada049c00121fd012e02589a280cf093424b80450bfe163a025c9b90096019c3e085a0811b1ffc09a80351b9609ac3bf853b0d1611242d7860080f700d46e581c28097000402590ff013e26e4033c94f009601bc04686b11379012e33889a3137201ec02580670b4202843e1809281430004018895d12a6257c4a585b90d6e10643ea8bef0aa21f9438b8d2d020a1f5c689407b8002012c033877300f6279484f89d312aa265c6ab89831e6a1f943f0803106c20db43848d4f13ce10547a687d51a5a094c2a8873d00d241845b2830912d901ee01880010096019c03d80b3014207dc20c808d13f627b44ed864f1ea61fcc3da883d104e16ec3ea40b38096019c03d877300de012404687cd0d6e16e44d089790fc2094c076408d9b6a03643d980da80f70004018895d12a6257c4a585b91e9e106452087d50e2e1c543f287b50aa234b408287d710aa255c5068e3f00f5019e4d189b90062012c05985a1129e1f0c037808d13ba27bc05f864f00cd0236059804b129e16843e189b70b7226ec34f8f350faa023438b8f750fad02fe2dc82bd171102ce4d189b90096253c22e80bf01431dcc0188001016636d479a80a101b6036434f89d50dea27bc7a78fe30faa34b471985ed00d203be65a862a8143000479a8db50f661ed415682af0142387c34f86f50a9102ce00089fb13da276c34f864f14023d4c05988270f6e405c2fd81290faa33ec67085bb10a502ce34f80b2817f012c4a780bf00de01246da80ef01b71ec432980da81df00043db90d512fa)) (q (ReplayFast.packedGroup 6 0x3dd412089652276153c5a2818b1eb6217c42991e5110616f40f587e11e9a02a40a9424185ca087411d41e383fe07e432d82411366053c4ee81d712be355c4c68f3503c609263f2824306c2091e3b98d4f097612fc31285490be214d41164241848226da11dc71f075a08ea120c1ff0436268c15281f90db61dcc38f83f700de16e43f2873706c208da11ec3ad0ee61c7c1fb823b8472018c3a08ec50ffa129407b423980c62d7438086ff0ea61e5411584ab06f22fca11bc5f1045b018c2bc84ab04f5086e4be894f009201ba10cc71f0ffa08644004217842e0d0a0ffc9c303fe34444db81f912fa1c7c10d80e1021a03fc110c5d3005d08762fa85a9150a2da422d421b8bea1c7c54287fd043346d41cb8741146212a40d58c7f06f20d620ffc34303fe07e2071c3ad06461b6c1768b970d4629bc03b91170cee038c21a839a842f1b6c38f88f5172e1a8c21a839b01c63b120ffc2a50db61c7c47a8b970d4610d455e839b22be18d460f8c2a82c328c460940579ff605942229025005e058402b81fe841f0eb40b28445064a0a52104c3ad06ad080626686d50c86416c01f8e6d169105063ab8837054a1b4432f87ad0282306a0fec8371ff60a8c1bb839483f300cc3384001800218ea0fbc0010c9507d600091e883db000410741e78002385a0f1c00108ad077e0008a1c83bb000423b41db800211ca0ebc00111fd07560008498838f000411c41c580023ffa0e0c0010d4106de0008dec836b000470141b3800242d20cec00120d1065e00083bc832300044ba418f800225720c4c001124d061e00089b082f300044f94173800227b20a8c00113b5053e00089fa829700044cf4147800217ba09fc00113c904b60008942824713340838787094a2f72050c8571b9609ac46780a0822f00040a889e4820f13342bf40eb906e03aa070c063022e02b63c1859e806700cc4dc4061821a018c7624033800200140198061176602b44f689d50b522d4401889e8815b000405680e10066276c002820e81c31a7c0028033015a01844a7804b0a7e041c07089d6820f253c5d9869f180e193c0b580491fc60bf442b885b113e1f0408389710f6a33d40c481bf178a0bac0bc826f043502b60188061806600140308001041e37b2030c06f015a253c4e1869f0092193c0b58033224a26dc60482110bf6300c030411780c64724086c5cf0e461f2a030c80108b616a44b3897d00c6018207bc5f10af10186172845b0b461c94762403380de018407b804b000a253c019869f0c3a14fc07089bc820f09b438582be81ef00c4030403380022ecc3fc89ed0062059c4f4870b16a2019c2da8049104636d43f1898506c20ecc3e0896f05520d5c019822b044a07845de82a70c2e1782030c00500c2024a070c64f1b6a1c2c5a882bf153e1f8c79881890212154c09e40c780023042030c9c3015a0184152883700de012c07084cd129e0124063897c81c31a7c327816b1582036c4a78c070fae04842ff8b45183e20041cb80e081d742dc182852717b90386152883712fa259c19180eb09da0fba06dc0db06d63d8a06dcd9f0d3e193c5608e630fae333c74e40c78daa018c60f859b0b3e18e42e384a50f1502b600289ba810f20dc19d8445204901864e18001000a01bc4a790ff000a01840254065906e307c3d287a70a423662030c935203626ec731864f158220dc3b980490a7e063c5a1870912fa01841068991081e021c2668064810f063c6da8c0710a6215446988a3092e02b46ee4061831e368c2058e631b6a14fc22e8061180e084442988570bfe232c4628801036e12cc0968cf50b1d019636a873d183e166c3d385c71b31018626685ac809b0a5c01740378aca1b3c29480f7027e3fec12b82510f5a1d7c0ae856e800b1efc00289c2806700cc17c877a8067216c4828c0510822f343aa40059372253c002806f009a00cc5a8870b0fc60dbc6df86b103c226dc7f1885b10aa229411b87810c3e1d6c0434033809a01bc01b80050ee6253c07080330d36119c030804913050186000804b0fa2159426686d500ca416c8f4811500c23ff462d8257044a094412a86f90956031a019c0e1009600dc266861d009a07840378005129e14fc0248dbf13061b5401987090fc21f8c1b787c3212e25b421f877901b61e02070c001006e187402681e100de00143b9894f009614fc358870b16a236fc3f1810d06de04f484b84b1097a35843c0866d0e821d2c3a48287046e060c62d88a1095a12ac42f8e2902422d14020803f044e1dac1da812281b71d2c3a482371cce2eba026c9b9009a253c002806f0a0a36fc01b804b0a7e1c2c5a8814f0fc604f41b7885710aa231406d81910b26156428e82ff0bf6160206dc04b0a7e117408b404d80de012c01b8005129e14fc26680010c3a36fc3b985eb01b6260c36a905b00661c243f087e3027a12c402640db800218742828dbf0ee617ac3858b510fc604f425884b91cca1de4497874100ca013662d873f095639b48224037800a253c01b806f13721ac45a880670b5216d46df88550f86036c4b54037937200dc0f080050ee6013428d806f00ce253c6df8c070e16215445182370ef60bfc5a280878f86259a01bc06f000a1dcc026851b129e012c01b89b880cf1c442d987e0806f36fc603902f0c3a14fc3858b51006e16cc429893511a6) (q (ReplayFast.packedGroup 6 0x1844db801b218636fc02482e5181226ec025ce450d4a1d0c59f850f0bf6040c42a8adf119a09ac15b401580de0054053801b0096015402787f91766253c05c89d513ae0eac4b58939215a019c0c582a9223201245fb8c9510b6009c17788bd11a204c445d83a90d1600d45ef8c7b088e0336231877e817326ec00a804b014e013c4a78061176616a43fc8055013f1f843f280670e260dbc1b3885b004e215445e88d106a614241eb8967126a0aa40dd911901720adc1d48bdf0d4d013e02a801b1386013c4a98d0f13aa275c1d5896b127242b43fe8a790552062c09a83a317ee1a2c55a8cc900ce0792027c01b009e354c1c08957128e256449587fd14f206ec2fd85f90746218c50688cf1ad2143c15b88550a2216fc907404f80aa013c04f80cb92de24f41548c3d17ee062c60180bf9c8a371c517409f87ae1d0c53c87fd0bf617e46048dbf0a1e02846c0404f80aa006c4f48971127e1ab415481bb2232062c5fb83a507462ad45b28a0d008e2152025c7c1136e270c4a78c09014e00540308dbf137639141eb8743167e143c2fd89351b02009c66881b911a2144415b401580de26dc10d8341009e253c5d9804b0b4200cc32d81e1014e006c2d48061180e2f2453e87e50a121c44013884910ae232446b888110a2005404f89a30c7a03c421c8990813f14d466e82c10a92398469f849680c3006c4de405790aa21043b8877e809f0d0c025c7c1129e26dc03787030682013c025801b13860b940f080a700c203c412d80770e82430c02b826f134616e422d406188ba18f44d180bf0b72006c4de89bb0fca0d7c1638f7c809f006c049404b83f2006c4e182e503c201bc3818341009e03c403080770e82343c02b804b134501de86187fd137a264408189b680c31f1c10e8d0e80af0eb45d8822500ae1ca42e78435094a3f6c26b40578fde3b12027c01b0e06430c1a082e508ba1b8406589a31e6a26dc2dc804b137a116c3a08dbf0ede09ac42a88cd137634b435282b680973d3c2dc87090fca12a4027401b80ae027c0188671129e006c02b831510ba012c490805710ba1684181823d00ae0c5442e804b0b42247c327869f062a0624181883710ba0a9403581f7058a0eb43848c1f01d5012e41b82a500ae1684330833b02ca30d40bb85210db6012c2b484f30c9a3b8485b401b8ce2253c02b83151232015c18185a110ba018400d80770836035438f86db054a0eb46158c1f013605646e680cd03e219e206ac0610036015c2d0885d00ee07fa00dc0570b42018442e86db00ee1dcc00d814f136603fc0af401b8e3e217436d82a51f32006c1f9860d00ee05340a88173030e03541a080e30b4a06ca06ac18703961dcc69783f701a9053642e807710ba1b6c3b98703134603fe0c780e3829a23d206ac79f04fe00bc2568a6f02d901de29e80e30db60a9438f88f50d4619e40f5843514de01dc0d2839b1c8208bc31a8c1f065e0352030c0570b42012c4e1806f00920b944be8061043a26da06ac71f183e1ea2054cdc51802084202bc03100ad01662d489a680af015c07f80d50406016405481f90482075a06ac38300de253c48c80d51345015e02c81f91bfa02a441b81ab02ba015c3e182030d6a0ec481286c2809b2b14026420383f202a411c805883fb3dac4b3405780ae08e20d5c0a903f201643628064810f01a42a68f8b1679015e101808704a2008402b40599386253c10d80ff01521dcc0d5806f00b2091c0fc86b50042015c1d886b502ba20dc38f821903fa0934585405782ba20dc1078445070e015a02cc0ff00de0164125421799f2268a02cc21b015207e410b81f90e3e307c10c805914621bfc2f88ffb093e13e2128c8370ad2083c0438165088a008481280571f6a1cd41518793007d09361d8815d106e149c3c8902509520fac762833e80b3307c41b803f1cda0a7402c8ac501d5092e3b98247831e268a0d5c06f015207e410d80ff048e02a41d881f90d6a057436c883704963a0478c83610e120fb41518bc317e206ac213867e8497080c4d142498fc21f941b4836b1a9d057e0af814e848f1b6403241d183a23aba120c8370636409419d42398d8a097438f918b0a3105362188427204a3b1410480e7178e181207fc21b015207e438f814d1cda08e460f86d509c203fc36e423d906e1b6c152806b00c908ee381894e83ff1b6c38f832711e907ae36d8b9682bf01244c640658e3e0192054c9b700de057c0fc81d70151078e2d485f50ffa2da43ea8d2d1601075e12e88f91a45057e05481d7079e07e415286c502be1d5c38f875d0536348a0ebc2a5015207e405b86c50eae30b2054c0a90ce106ce172823b0a6a0ce2054c1e303fe07e432d80a91366053c4ee81d712be444c79a82490fc102a605489b6831f16bc29a8b0719f102a60ff81e31a2202a40fc81eb0366063c0b9812d0d5a3dd43b9871f047a0fdc0c88063055206ec88c8b451c7e3d6c1cb885f141a212c42c82391142234443c87411b7636e43fe868b056e35242308e0d104907ae0ff81e31a2202a40fc865b0ee616e47a787e506c207ac12083ff0be217d411642418b721f941b082430cb6302412341eb8b721f947a782431a5a1f54688892f0dde25243568c091a9e12fc7a685490aa21ec403482c91d5a2d92054c1f90ee625340c389a7135625ec49986ad1812) (ReplayFast.packedGroup 6 0x38e178867681ab001418e8029071235bc6c38e00819b001412280cb805a386c2528ff6818343a43228436817300a490040b18f3a13a2021c01b008502be1198004815316bc7408f190a6a0296121807b097e152204fc00504ea3c02025c04b00dd02560348966812300142b2825880970d0c4dc89bb0096270a043c005099a190c61a831d1916306c60580050b9e021a025c97d0122024c002869f0c9e05ac05489b71cc6036c025831d00c20a944d18dc3126a0014327869f1cc605ac42985370181024634f80db1cc6193c0b580a9009626dc2668091012600142668643063a0184605829d094a00fc2e4810681230e5c61a88010be20a42043c4a50cf63bda034c39d056231b471f8aa100d10206002883706560a9404c83f10cba015203dc01b1d020bd473f40699cce079202fc5350b5e39fc57c805f0c7d0186002834f106e0c7403580558e12307c3d5404b8d3e193c0b587e10fc6404c1b5813d0826214c2a086de809300140d181991ff61ef2022cb510e16168c05240438b521a2201acd9f0151006e15d80048033208c14f832924521784310401586ee305a002c67100f601bc02a89c3129e00d400a80430c3a0064024804b00c2011400d80051232259c49a848913460aa45a28c3d17f2020404f806919ae1dbc3648a0d012a3404043870909b9012e00c80150086080402540819b7e24644b38991126a0aa472f8c3d17f20242024c94f1386012401ac061008a00d2024c94f1386006402280610162259c05789670042010c0b28015000a15a4266855d0ab615dc02d8081086a2b2c017818300961b545e580491e2102c603080450032005400280b712ce02be025801b187a2d14021861d0912268c739809f072e0bfc3b88a0d0ffa1de426c85f10e121d8c87e802d095a02ba025c01b21bd012611385c71ca500664a789c30092005400d80190f8600d44de4019802a010c03087c300961c0c100801880970054021800500c2078430e845d016e36fc4d1809f0ede3cd444284b5169a39d448c4049929e270c00a87c300c2012401ac03512cd01260308015000a010c23d87c303c202c4024804b12f21af405c40b1866e1b2c266857703360a7c1e8403585522fdc6df803481571c4c14587e3047e3212048c01301222154388850d0fc212f42f3409185fe283423587fc803336fc021861d03c2006435e8963122a263c07c82a917fe027c3b78885096a2d34058401983c2268c04f8f3501222d1461e801881233cd44428b4d11d6012448880690156025404881331542180205cc96112f62d1461e8bf9003100d661e8b45006902564428b4d0ffa2004055813105fd010e021806e811b2f243f085af134d010e021807b8f7e005202ac0450b41010e4a789c3008a26dc030804312cd01163e18014808730f45a28dbf181202fa01ad02f00ce28ba00ccdbf013e1dbc17f8056802b01bc4dd894f0032168404a80190b421c0c02a831510ba018400a803512320b946038dbf08be1d0c1a086a50c3a1ff43ff8d5b0bfe2b7c6e581e90c8e1c24429876511d202341e889a2806b006c0e24019929e00644dd4033844a1b7200cc23b0066196c030801500aa02e406a8dbf0d4a019c6038855117218741a080451386259c1548bc5192a032c2f08121003206ec52c868b075200d45ef8c7b019a01ea00cc85710860aa4424887110b6224442a88b910ea065400c8acb0fa632dc0218bd90751035602a80150476187403080330cb60d0402287410197270c41183b3060d02e630e80330cb60d04022809480f7283414481c2808b301c35280671b7e1d0c53c902f0ffa04d442a885310b6215c45c8a0d10f6234c4488c3d03d206f4135807b19ea14ec0ca87b30caa0b2c1678497008901565d989c300c208ec1a080150c3a1d0c53c87fd072e17c409180551345006615488550d4a028400c40af86ee1e145e186e280ab29e435287430ffa04d46df876f1e6a02441d181e5156e0152048c091013f36fc3b78f3510a9024609a88b911d61d841d3407b8d4a1d0c53c87fd0bfe0e9c7a081b900f631ec231868a80ab1a943a18c3d00ad013e36a8643007d012e19b816503f61cac70d86dd06f201ca00cc85b10ae2244057401580de005400d804f1b5a0064025895313aa275c1d5896b127242b448e82a90092062c88c8bf705de024404788bb16762f1432a884310ae1c443f084b9206d012e4a789bb002a013c00c804b176616a43fc80611b5a027a025c0611b5a270c68880cb00aa0f5c3a18b3f14f20aa42fd85f907462fdc5068dbf0a1e215200cc015009e36b4019865b0036078400c8bb3129e012c4ea89d7075625ac48e8067055232545fb8dbf10b6215c42a8891014202be0ca87a3108502860df8bc505de02443a3404b8032253c5d981e1002a013c6d680330cb616a40308049181236fc5e485090e22216c013884910ae215444888d7110226ec4b386a506a60aa45e28c9519ea065424b8e61059d00660f08015009e36b400d89c30096354c1c0895312ae251c48789590ffa29e41d283a30bf2217c431884d119e040c3798019056e188c17480ae8097270c0f089b7009230240308dbf13761a943a18a790096143c1d18056809f1f044a789c3009e344403089b705ca26ec02ac3d70e8629e43fe85fb0bf236fc604850f01422b7a027c1e11386)))) (q (q (ReplayFast.packedGroup 6 0x9fc0d5849501660d1481f408f92f60654029c5af0e261f82022c045027a01040148bb30ff21f040298107091e061402fc965056216da029c9e1135a328c4cd4045808200a45d9818b0f82011403381071b82014c4ef892100be26aa029cdc1030a023c4d44045827a01040148bb313c227a44c389ad01a225c2020c04500a604f401480cf137a25f44dd800500a203c43e08dc11766019c4b382b1192a246405782f118de03d41c485dd010a214c42a88151e56028435180411075033e0298045000a10cc5898350808b006c014813d00a61f040b3853f0c3a2ecc02289bd00ce041c6e08051019e277c490896f13321c2c5a882b10fc616d442a8857110a141c4378155180a01c4009866710823a5a067c029027a1f044de81071b822ecc03389b9011f006c3858b51153e14b42da885510ae223c4b3908902750146002856901060cb40b280cf06220082022c005027a059c01480530f8214fc5d9845d004603e403381071b8201144ef892112de1c2c5a882b10fc6168c2da83610122214c42b8169118a33d45d687b70306194471482e101a6023c02d8050808b014c07c8565008a26e2083c13d02ce00a45d98067130a260c7d6864f16a21f8c2da810681f304f44de405380de014c09e80291766063c0bb80f913aa275c4c0891d132a269c6e085af0a6a1f642a488170cae329207cc13d00522ecc0bb808d02be196c2d48a750f82090c0ca8dc501f21424033885502da00140148bb314ea05ac0af4177936e00140c7813d02be00a45d985a9179229d438483610486067c0d285090e2206cc1788c6f01ea05dc4be41b3800a421c0d3832b0bca1eea0d2c13d02be063c0148bb3179229d412180530cb6261c4cd89231b8a353c05784bb097e179c49f419f800a361c8538f0105e20684351800e831f00140af8053027a00a45d9818f011a06944ea89d7130224744d38dc10dda1c4429a87d91d0239fc469885706c2016c2678f01231e067a0d2c00508ba196c5d985a914ea0d841218f71032a37143e080f91b921c44465885510ae23140d586a5034906ae4b789ab056214d42a48d3f083d06962848353056e44ec29a85491aca32cc20f40f9935a14d407c418f936e057c01487c1000a00a45d985a9027a2f2453a8709048608144be8dc5137a1c44284817790aa05b64b390890c61014e037815f02da029c09e8029176605dc178818f011a1c243e0819b00ce1c4c0ca8053134e16bc29a8f1280a716a46e2850900a61444211862b0bee32d2029c99912c624c4158885500a5066e67c89ac832b261c4bd876f00f5063e002813d02ee05b4178832d02be00a45d989b7000a3bd45e48a750e120d84351834882ef00140bb8028831700140bbc7c1004505b600280291766057c0d3824f011a1c2433e840b00522ecc0b68f25134d05b60028029176629d40b5c3611ee1057e09e814d83da26da09ec0310051040e0028103004504ee7ea8478820f006c4c1816b1ca1019656d8004805301bc4e18065005203f64be8df5137903ae002831d1916091421a802d0e5203f404e40dd89c200ac075406586860014032802912fa012c18e80dd020e0e2428b8e591e023e1409ac079095a19ea08dc005095a1ee2083c005009600a4032824509c203ae06584a501d6386c8cb40eb8076171c79c857c81bb001430e853f0dd2001c12284b1086a027438487e10fc60da409e409d800a2a5433e81a705e10196014897d21860e744b380650f8e010c6874065800a00a40cb804b063a03541228e1b0196129437f8ae320923adc63584d1219e15f2026ce1b000a10d42e785610ab62af45718485101a003a014c00512fa012c32d877315b6041c090804d070600a407585af1b863c6474085430a9100a60028121106e0c741a78065013a0014015802902c60e2408d409d800a0484032834f063a20dc5628245013a134427385f10ffa1d043d2867305be016c73f89a2813b00141228ac50242019456d865b15c612c43b9809d0b46092204ec005069e0c7427384d7094613dc61a8583007202748644065800a0d3c18e8adb0db2040c00e806500560e245538c0b084e30d4226848c80cb001436c91d704890136002804b024607f43a0804d02c60e2404285dd1e561584216811f01ba0192026c005106e2b1409a843514be01340178b27023d04d60028ac515c619f40d48ffb005e1584293800f0946135a091c005106e0c741a78c8b158a091421a85d915c6158426b800f093619f461a82d907d636841f44121808626da083c1070685047e0028435085a19cc7ef4007800a13340b18389010a047c2b08f2b000d041e002804b024220dc1a7812302622b14122810709c2139c2f885c70b921ff461a803f0e820a74140827d050904c60028837063a00ac0b1851718161b4c61a4123800a0d3c18e8c8b099a2b14122843515c6135c23f85608243001418e804b15b603fc058802108361c7c0088f85019a00a41c48ff71e0212b403c4011800a00440028245158a0c7406584a515c64124268867a81631b6408183c9003a14940028103003a1b6418e8a5f048a42a45538427092613bc0588676820f001418e86d91dea182c47a8edb005e109c52f82288207001418e86d90d5d03fe002831d19162b1412284350b9e2dc427d40fb81f624fa07cc13b0a9103ae4d584db2101) (q (ReplayFast.packedGroup 6 0x26404085c900a9026e0028095002220dc00183030046132433084810712297c270852709ce172410f83c6812b00444e18005054a01841a788370fc60d843c684f1072e1ffc3a083d480db1f8c1b0806c80f3251418b892880db1eb479683e8808f25941878916806b13c40ae83c705060f52008c0110685009e489830f12c100464e18121138600140018303004e03fc0088f85000a1c7c066838911da0b7408d80788023011c01380ff0162106c0108010804f011c001901b00da001c4be8027062e24f401a893a80db26dc023809500060c0c036802b005a1c8c2528c770f3e307c697809b079901b60028a5f00da12b416d80c3240102560028ced0f2e0d8452f91c30fc61c243cf4047936e270c0028adb054a000c1818039008e0254015802d0e46129412f8ff6812b001452f806d095a12ac61a82dd07ce311c6b784df017901b60028a5f00da19ec16e406d8036168c0a3811101ee0ffa023c00518b2173c0238399022613ea023c00518b2173c152842f0ac201b416c820b0396011c007406d800a31642e7842f0ac21eec023c4a10cf500e600d81e105ca000c0538319114e22a4457888912fa30046e281531556011c42f88550e9e367c4ef403792720c344b5402992d60c3c48e402798023714490891f1eea147a003c939062e2472001c06f00061efc01b8007004e1c243f080290071010600286cb2335009e0038037008200e405085af1d021f841218195000a006c01380ed0006202c6e185af0fc23a041218535012a1c447748df511a6215c4a289a110de152473f8d31081a205c2678183108605d403640398082038c01c4071814201a67408361013d00e600187bf006e009c00380ed1386065c07a80390e121f8c3f0819d1aa206d41b486bd1bb2386c06a81d518da285c7c38cd3073a0ac426e813310c60bfc44a887d113605c472b812a8073001401b8007004e03d44e180ed0006202c1e1804100721f840ce81b503aa37646368cd309ba04cc42f8dc900d100e601b8007008203d44e1809500721f7c4be80271bb2100c31b806912d500e63f2819d03aa285c1ce82b10e82351a003c007000a03b438487e306c21f842d1815e800f001400d814301da00e40678003004e00dc30a80070c3a14fc3df811f0fc21f8c2d185b50b660d8409e8f0112fa26f41b480a310ae21244a289a1125225dc437888700260ac40aa80708287000c3df800501da00e40018027006e18540038005019e047c21a81431ff63bec88e4143800a10d420580cf027a29844de80a3030625144d089290bce1ddc642413d800a10d452f842d010a155c007802f03421e8416d83e507c6379a08fc00515c619dc33e8b131ff615842ad800f04260b5c16c84a3023d033e002832d0ad228b2003c03901da001c70d803901da000c00380ce823f0bcc46340cf800a2a540678143005e047c1118691030100e601c813d006e03d209ec005004e03b400181450fc2168c09e81690cde08542b04169800a04f401380ed000605143f087e306c2168c0b482771e5505a6002816909a610b433a8fde82d313ec0024163800a057e40a8e1a827b009c076813d00050516384813c823300145d9819701aa09142e784cb0ac2020c08c413d800a033c52f813d0286047c7958691010a05bc0c04143800a2c4c10982210ac104f600286790d462a5430581a1001e174c90086f6806f03b40138037000504ee00d87e505ea1542083c0050d8a466a01bc6c5006e1d5c12e8d2311ea34bc0be84550d3103160028837065a074c0b2829d05461b4c1f5803f028a172406284e700fe39aa07cc97912f6328c4c140ed80061efc08380ed008203e404ac0030d0227d404a8986820f010400187bf020d01662d7805882733eb409c40ed976603b209cc01b0fc21f8c084851b130e25e44bd89830ede10643334095812a25c2094c0cf18b1041e4e1877300061a044be809512cd03f63ab8744816700143ab84530e8902561588128804f009c01cc7bf000500a62d780a0804f02cc01380390e12000c3f087c301c646e2013c00500721c2401380030a7e02dc22987c3005218744e182930fc61f8404a801b130e25844c18025987a0092050c9b3014225ea07cc97d1bea270a07ac9c3008626046fa89d6807300e4059c02701fa270a051cdf512f900e60028041000602cc01380ed0d920cd430386790c1610c421381a1005e297c2eb8079222e31cc05181450272166c01c8517209a065c1f640ed808200a4071c61d12fa02544e140d3834602f2068c70b1371033e01685cf028502ce00280030f86008a050cdf5135900de8968004804f000c3df80050006009c0208023006d023e41b815d0b9214ba045c18d1ca101160028a3d0dae1e3201bc837006e1d5c04580ed0e12306c3f081630b4616bc297918d136500de002803708a632fa013c031004d01063e18002804f001400187c312fa009c19a86cf0eae0974691871f11ea05fc0be8a0708de14c2014c97d004f270c4db89b912ce2e2c6cf8c011fc637141ce8e3f10aa2a84506400380de00140228041027a00a45d987f90006123c4d185af1cfe3a042a487e100b60d842058709210e038a001c005008a196c020813d00522ecc3fc845d0f8203e4247808f1b82268c2d7854b0ede3a046e187e10a92016c1b0802710ae1c2400182e11192) (ReplayFast.packedGroup 6 0x37c44e74001800a061c29a81a702a200042d2805b1fa61ca46984039800a00f400380350096069c5d9805f081600e433e405f87063a6c4d1404b809601ba02ac53519ee0542025c0070f7e001404b80350052001c5d98003060603e41c1805f19e6077201ac0af000e1efc0148003007a059c025809f01361a3c878864f0e16000c04d83030069012e01e8055029900f60188006806b00143f18f470cd100a63e08006804f1f0c6434007804e000c01e8c870f86001a008c6a520a5001e002803d0052000c0138071000e0c0c01a8f850022012c643806b00f237d406e8005048a297c28b81351e0101c60018913062e24ba003c0030022009c01e804b00d601e400381f312f900f60138003007a419a034c931061a258a02ed1d9126501364b8830d127d00f603787c3006a01340148011007a01744d9806901b9017601a804d007a004402e80a301b9017601a804d007a00a40538011135a33e406e404d800a02e4122403d800a00d400889c3032e0354122802d096226f401e897d1c3637d43c7403d804e004401e84d9054e00440cb89c30052000c18190c3072e0fa41b087e30fca1c4c0ce83a1199e122c6e289a68097248c18b893e806b000c008802720ce1f0c0494029800a009c0088003060600a46438c8b006a091421a804b1c36047a025c005006a000c18180270052321c6458245086a01ac03c80070096010c2e784fa8097001401a8003004e00a403c80070606321c645824500d6010c0264035804e000c0148011190e01e43e1806b21660c5c02e402980de00140018303004e004401a802100e2012c04182df035241244e180f500ee00a40028119086a480203bc0050022009c0018303006a0084038804b032e270c17890c312fa0e744b38ced01aa3cdc54a4071800a059479e404b80de004401380031386012c3e1802992fa00dc6e28c01137a37646e080be804f004400181e10052187403880770102023c34b809b008e009c347804121e202643858b510d6211743f185c30b820da46ec884110aa1dec3c088db0e92144a04cc01b0d1e011c04d851b21e21c2c5a887e30b8617043338419019a2042047c005010201c4014861d03c2029c04b804100de004400181391386006c28d808f1b8237646fa80990ede370c42d88af06320e746368e73132226e409784190e16199c5d54099803637d46ec8dc10a36071c4c789a90e161f8c1b58193212e1e02047c51b133627844d6841911b2367c6e184868103001403b80710052187400880030a7e185402a8697013643c4013868f0e162d443f1836b06d237d447284b118b101de3e18070804f009c001407180e2270c4dd801112fa26f4681896680e301bc00280770096361c52f8029002201c406e4077809600a400880ea805300a4020808100de004401480f500ed0206008806f137a26e48dc8b5080ef001422981288053000c014807712ce0c3c48c4077800a00a40088197138607840018303010203c40258d8701aa297c1cc808f1f0a01dc0f380f50195023e21a861101390206002831f009500a600889c30052035a01cc1df1c3500a60028011012e03c44e181e10052361c127836100de01dc6878e931b2500a600889c3036e00e403740118022023c833800280230014047801100060c0c36882a5005220dc061809b018a007c04c87ad0f5e1d7c040845309aa05741c98df8818b056c5dc80448187001441b82a50da2025c26486610902297c2938be7166e1d7c0a484e680530044001808f018601bc06280290166011c2dc87e10e1203f2066c30f12c5031600880c3000a0a9436880fd0986306c52f820681870014008808f00060c0c01180b107921d5c00282a50da2130c52f80c3018a113c34c81f105b5031615286d109860254083800514be034c16d40c3800a0a9436884c314be041c83e81d10542073c697803f005e055c54180c3089e1c0421e87990925030e24887991bf502f65238004816310ec00240a1825a0c340c8409b83220c3c0c44095800a073461f408f8f860042043ccf90086269a035c12d062e062202ac31100090046008806e806b16140024011800a1dcc0018011006a01ac0438055190d021e03580350ee6000c0438217062e24d2043c087006a000c03c806b0022048c06180b11375021e0028011013601ae0028035002220dc001830300d6321c799802302ca00840368ee707de297c1cb833d0a4e0d2a036c00509920a7415180950dba03140d784e680d7001401a801100060c0c1a78131014201e40358087011e01b45628245216e13843a08a8d09cd01b6002834f106e0834030806c80d7000c1818011017a023c03540c392760c5c48f408f800a02840988837053a0a8c04a86dd005e14bc04783dd007e1274709857c80d720dc001830300c201ac3f087e30b460d841f483b5186a02541e540bd800a13342b280910ab6157421790b0814300141a7883702ca3a2404a864909c21b7452f82a303a502562e387ec806b00140018adb012a00d40508697013e43c4058c0db12f9028600280350022026e3b98055814e132410b4035812a0a94008883700060c0c04d869700aa00d429486e700d9027e490830f12dd02060028a5f21a61e3485c82831f8500d600280110136015404a8837003e02643f18361006a1e3202ac005054a20dc3848cbf003e))) (q (ReplayFast.packedGroup 6 0x1c01480570766022400a8bc300d5002e01a80610002016c5d983410052015c1d9803b1786005403582a713fa00bc00784b10016185c4de80d10fc21f8c02885b5047e011a030c03100b5000e00180391345016e01a800100930d0c01482092386016201ac0350092268c01c8bb2809300d44d180390006024a01cc5af00721f8201dc3af0456017201cc5350b5e00041a080a50fc900d600080530052008c02f803f00e210a402d8183007200d4251840900920d0c5d98057001600ec22c811500a32f2408b8a6513a9012600080230072016c0148007075a418474c8ea703de0fa41f38bbf0c82012201ac0d1006a00c44de403f80a201aa01ac9bd000200fc38480070052008c152805f00a601ac0388429094607242048343078241840308bbf006901e6000810d00a5004600880fa8037006c08e40778036036203ac01b01e5001638c800480e71e6c00240718f760012036c4cb000901ae295800480d32a64002405f83b2001202ece4b0009016e746800480b3429c0024057950e0012007c00f00090156229800480a7316400240518c660012026c8150009012e0928004808f006c728403f9c56001201ec01b203100e66458004806f2ed4002403590d20012019c31d000900be0428004805b2864002402b86fa0012014c375000900960cc800480470cac00240098dba002200bc063002e00260048004803324cc35c89a88013018c004401780660d72004c59f009e12940d84007800a00041ba832d000e474c05d85cb05ba00ac03a80091766032454383b30016392c0ac827107cd00260378005065a00041ba800705ba016c2e591d3017601d48e380090032005c0b28e7f13660014015800106ea0b6c70d8eeb039241343a08b7e802f0014004801900020dd48e3832d014e270c02c825b002d0066002832d00020dd400382dd017601d48e9801902ca138436a81271cda1d3401f4019800a0cb40008375000e0b7405d807523a6172c01681971c023ef40ac83be8013001400091c7014e1dcc10b8005000e00041ba8103065a474c16e80bb00ea10ac3998b67000a02ec196837505ba474c03a842b0942098c20440078002001c01a8009003201ba004c005065a0dd45d98a870766392c8e1827105c60f9c03f8159001100660028007006a00048e380a7006e0ee40118019033600e400d8933136626a402e811c8033006c0028035000200dc1dc861d000e0a4c8e38341004a00a44f389e10ede00643f287e10e12406438c81051efa17ca00cc01b000a00048e38007006a00dc30e83b9004a170c2d1802912da008c4f389e1187a1dbc49d830d132e0a4c0b2832d06ea0d04039803d0fc639441188d69005e1d042528a57003100f600287090e261c644ef830b08820e945174029800a001c01a8001006e0ee401191c70c3a00944c882930052170c00d88d9083200041a0803d0e161f8c695808b0ccd00f6002801b11b200041a0893f12e200f44f487190e121f8c0458d2a807b10640dd864f1b462e8415a84431d55009614989b3135201744d6896516a21c2c3f1801b004900de0028007006a00048e380a7032e00dc01180470096014401e804c80a3006c000834113a6427c4f08f4f0a221f943b781010c550136002801b052600041a088d9009a1c6438487e31e9e1f8469581091ca2063449c404d836e16e4014404b9336265c6a88b50808f006c0008341126626a44c789a7038e26b4590870b1fc616fc72887e2806f00141968375075a0fa41388208806b001400091c706ea025c4d18037027e052c01a8bb30766011c02a4035800a00048e389a3012e00dc0a581db000e05e409f851b03c20cb41ba814f006a14d41ed81dd21e6016c1718183038234ac2078681016a1c3c17d8c3d00ae232c3a4877508962e3201ac14f027e00d40638172806f001400091c71346001c1ba80a7006e2ecc1d9803d008f208c1cf403d80020d04046819b0e221c4c03d4037800a001c04b8001238e268c0538037033600e62d7853500020d045a88549132e1054029807a806f001c0008093006b00141ba84070e3100a63f287e1048600041a08715083204ea010c0050a6a00041ba8e5b079d001e03780050002001c0648773238e0dd40538029004200d40e9821700d900d63b9800319f2021c4d94029800a0004003832d06ea008c1d68015178600660d682da800f001400091c7065a0dd405384810032001c0374019800a0a941ba8a87076620848ab400793461dcc67c8003800a00041ba80631432270c1cb8237100100060038001000600643e08c86803300040038003007200d400080071766000c18180190052017429a85af006e208c0b2803d0a921f9420583610c06039433e4037800a000c0008019005201740118069000e2ecc2d7897d014e00dc023804d0846144404687e507b617dc389836b01dd011e5d9877319f100d60008007000600d401cc7c1014100d600080071766000c00c87c100ba16bc01e804d16a23b9200cc005000e1f040118051000a000400387c10006020c5d98303006e16a47aa87e4800300140038bb3000600a401a80010136011c29a85af0032069c2a4840b17d900660018001005243c40038bb3013600d402385af16a200c43474001806a001c5d9804b0072000400281651046069c04b810f0cfa006487480c122a2) (q (ReplayFast.packedGroup 5 0x1f0c0024001801e000c1498031001e000c00080190526270c28280090036004a000c00f00060a4c11a800513861414003801d0002002c006801a801f000401b80110006003c1c28001068202a4009400f8022000c28d8001000a0094029803f085e003c25188988023019400889a3002e007c2d78005000600040a080210f99007e00380230002001400f907d012a1f0c014806301fa08b4016835d1836196437d8c730532102405e4017800200140148045002e1dcc1e7801b800a1a040f189b6802f0044009c01b0009004601a80058026000c00280310021001600280370001004e01780048013000c00080090b5e33e46c58e811e32005c25f866306650016409800380de000c0158001006e00141d9805d004e09c4014803b0026208c1394013800a2ecc013801300ce00041a0808d0e2601ec4d1402b8006000401b80050766017401382710766015c014802b00e6178440381371df100ae0148e1b19ca0132013c031000b0014037401580920002002c0050606000c003801500d2009a00ac0050006001c00080370056321a009c039135900164e18003006600041a087c3009200144de80670026011c4d140138066001400180010f86001c02189b7009226f481780670082196c29f80b7002a0e5c48c87ff10021d2c2ff89351322212c00980ab00ea232421085b50eea1f8200ac029002a3fec0b1802906ae00b406f8bc30082047c37f842d01d2416a002c0010006001438487291c361f8401e80e70b4602b2024c04104ba1b1438f875702fe23d400286ff0d32309450584f4808f3a0478c824300f500f6812835906ae039c60e403980020d042d785351d0233e43f08d8b0fb212fc01e4033800600be0008037068600ae000803b0052001c02c8033075a41840bd8e990601005e29a87e88013002401580168007000c037400b8062000403c80e10052012411685d30b2201f2001c0030f7e002a012c0250ed9000e0058003134600e400dc0010076001438487e10b46013c8dc40038a7e002c01780470f86270c001800b0d0226f44dc8007190e006c03b892c808f00bc000800b008e00a4011805f00a6015401f85d900da01c42ab84a303921a4c2044047800626f44db80d1179100be000800b000600bc02387e10b461f8c1b08201032e270c0008007007600143c381f50be2308c7078c81100231845c240478016000402a8004805f1c24002400d8eae28c47fd85650122073c006400380060004014800b0eae28c402387090e46306c3f0804b005e168c03580e1178600345e483d3021626da023ca3100e63d94736806b005e058201ac0b10165002e02d800b0002) (ReplayFast.packedGroup 0 0x19c40378001001e12240014001800e000400a8004800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438325 : (runProg 6 (evenMask 217) (s2438325,get4 s2438325 0) p2438325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h58 h59 h61 h64 h107 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u96 := (R (R (R Z4092 u32 32) u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438325 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,Z993,(R Z1661 u161 161),(R Z2404 u43 43)⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,(R u71 Z1155 71),Z1840,Z2594⟩,⟨⟨(R u6 Z647 6),Z3818,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1369 u89 89),Z2005,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4082,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,(R Z2274 u107 107),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z3299 96),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1035,(R Z1718 u2 2),Z2439⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3545,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1202,Z1883,Z2650⟩,⟨⟨Z686,Z4026,Z686,Z686⟩,Z1404,Z2045,(R u117 Z2781 117)⟩,⟨⟨Z880,Z4112,Z880,Z880⟩,Z1550,(R (R Z2328 u105 105) u125 125),Z2903⟩⟩,⟨⟨⟨Z368,Z3320,Z368,Z368⟩,(R u6 Z1076 6),Z1746,Z2480⟩,⟨⟨Z566,Z3632,Z566,Z566⟩,Z1275,(R u6 Z1925 6),Z2666⟩,⟨⟨(R u71 Z726 71),Z4045,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2122,Z2806⟩,⟨⟨Z916,(R (R Z4130 u43 43) u107 107),Z916,Z916⟩,Z1572,Z2346,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨Z428,Z3384,Z428,Z428⟩,(R u7 Z1118 7),Z1803,Z2551⟩,⟨⟨Z610,Z3742,Z610,Z610⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1973 7),Z2689⟩,⟨⟨Z778,Z4063,Z778,Z778⟩,Z1481,(R (R Z2168 u105 105) u122 122),Z2839⟩,⟨⟨Z951,Z4149,Z951,Z951⟩,(R u96 Z1629 96),Z2371,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 Z3243 123),(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨(R Z469 u66 66),Z3473,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1170,Z1846,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,Z2019,Z2753⟩,⟨⟨Z854,Z4087,Z854,Z854⟩,(R u96 Z1519 96),(R (R Z2297 u61 61) u173 173),Z2889⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3303 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u117 Z1043 117),Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z532,Z3582,Z532,Z532⟩,(R u57 Z1220 57),(R u117 Z1890 117),Z2654⟩,⟨⟨(R u7 Z695 7),Z4031,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,Z2054,(R u117 Z2785 117)⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,(R Z1558 u32 32),Z2332,Z2908⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3327,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),(R Z1769 u3 3),Z2485⟩,⟨⟨Z576,Z3641,Z576,Z576⟩,Z1286,(R u70 Z1941 70),Z2676⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2814⟩,⟨⟨Z925,Z4134,Z925,Z925⟩,(R u96 Z1614 96),Z2357,(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z437,Z3390,Z437,Z437⟩,(R u7 Z1126 7),(R (R Z1823 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z618,Z3750,Z618,Z618⟩,Z1339,(R u7 Z1978 7),Z2693⟩,⟨⟨Z792,Z4068,Z792,Z792⟩,Z1490,Z2262,(R u117 Z2844 117)⟩,⟨⟨(R Z975 u148 148),Z4154,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1635 96),Z2377,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u123 Z3255 123),Z141,Z141⟩,Z1002,Z1698,Z2424⟩,⟨⟨Z480,Z3495,Z480,Z480⟩,(R (R Z1189 u8 8) u32 32),Z1850,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z668 70),Z4017,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2028,Z2767⟩,⟨⟨Z863,(R (R Z4103 u43 43) u107 107),Z863,Z863⟩,Z1525,Z2304,Z2895⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3307,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1057,Z1731,Z2466⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3598,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1229 57),Z1905,Z2658⟩,⟨⟨(R u7 Z703 7),Z4036,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R Z2062 u72 72),Z2790⟩,⟨⟨(R Z896 u66 66),Z4121,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u96 Z1563 96),Z2336,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3353,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1099 70),Z1778,(R u57 Z2496 57)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1949 70),Z2680⟩,⟨⟨Z752,Z4054,Z752,Z752⟩,Z1456,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2829 u53 53)⟩,⟨⟨Z931,Z4139,Z931,Z931⟩,(R u96 Z1619 96),Z2361,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3417,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1139 71),Z1827,Z2580⟩,⟨⟨(R Z627 u69 69),Z3767,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1993 71),Z2697⟩,⟨⟨(R u1 Z804 1),Z4073,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2266,Z2857⟩,⟨⟨Z980,Z4162,Z980,Z980⟩,(R u96 Z1639 96),Z2382,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3292,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R (R Z1027 u5 5) u53 53),Z1707,(R Z2433 u107 107)⟩,⟨⟨Z503,Z3517,Z503,Z503⟩,(R u96 Z1194 96),(R (R Z1876 u5 5) u53 53),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z676 70),(R (R Z4022 u43 43) u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1396 u32 32),Z2038,(R Z2776 u53 53)⟩,⟨⟨Z873,Z4107,Z873,Z873⟩,Z1545,(R (R Z2323 u105 105) u125 125),Z2899⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3311,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),(R Z1742 u66 66),Z2471⟩,⟨⟨Z561,Z3608,Z561,Z561⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2662⟩,⟨⟨(R u71 Z717 71),Z4040,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),(R u57 Z2074 57),Z2794⟩,⟨⟨Z905,(R (R Z4125 u43 43) u107 107),Z905,Z905⟩,(R u96 Z1567 96),Z2341,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3376,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1105,(R (R Z1797 u67 67) u107 107),(R Z2511 u53 53)⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,Z1958,Z2685⟩,⟨⟨(R u96 Z771 96),Z4059,(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1477 u89 89) u125 125),Z2161,(R u117 Z2834 117)⟩,⟨⟨(R Z945 u67 67),Z4144,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u96 Z1624 96),Z2366,Z3098⟩⟩,⟨⟨⟨Z453,Z3427,Z453,Z453⟩,(R u71 Z1148 71),Z1833,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3811,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u123 Z1358 123),(R u71 Z2000 71),(R u117 Z2730 117)⟩,⟨⟨(R Z814 u145 145),Z4078,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1510 96),(R Z2270 u107 107),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z986,Z4166,Z986,Z986⟩,(R u1 Z1649 1),Z2390,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,Z995,(R u65 Z1670 65),(R Z2408 u43 43)⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,(R u71 Z1156 71),Z1841,Z2610⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,Z2011,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z845,Z4083,Z845,Z845⟩,Z1516,Z2276,Z2886⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z3300 96),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u117 Z1037 117),Z1720,Z2444⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3546,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u96 Z1204 96),(R u117 Z1884 117),Z2651⟩,⟨⟨(R u7 Z688 7),Z4028,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1406 96),Z2048,(R u117 Z2782 117)⟩,⟨⟨Z882,(R (R Z4113 u43 43) u107 107),Z882,Z882⟩,Z1552,Z2329,Z2904⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1749,Z2482⟩,⟨⟨Z569,Z3633,Z569,Z569⟩,Z1277,(R u70 Z1935 70),Z2667⟩,⟨⟨(R u71 Z727 71),Z4046,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2124,Z2811⟩,⟨⟨(R Z919 u3 3),(R (R Z4131 u43 43) u107 107),(R Z919 u3 3),(R Z919 u3 3)⟩,Z1575,Z2348,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨Z431,Z3385,Z431,Z431⟩,(R u7 Z1120 7),Z1806,Z2553⟩,⟨⟨Z612,Z3743,Z612,Z612⟩,(R Z1321 u122 122),(R u7 Z1974 7),Z2690⟩,⟨⟨(R u96 Z781 96),Z4065,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1486,(R Z2169 u122 122),Z2840⟩,⟨⟨Z965,Z4150,Z965,Z965⟩,(R u96 Z1630 96),Z2372,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3244 123),(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1693,Z2416⟩,⟨⟨(R Z472 u66 66),Z3488,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1176,Z1847,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,Z2022,Z2764⟩,⟨⟨Z856,Z4088,Z856,Z856⟩,(R u96 Z1520 96),(R (R Z2299 u61 61) u173 173),Z2890⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1045 117),Z1725,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3583,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1223 57),(R u117 Z1892 117),Z2655⟩,⟨⟨(R u7 Z697 7),Z4032,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),(R Z2059 u72 72),(R u117 Z2786 117)⟩,⟨⟨(R Z892 u66 66),Z4117,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1559 u32 32),Z2333,Z2909⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),(R (R Z1772 u3 3) u43 43),Z2486⟩,⟨⟨Z577,Z3642,Z577,Z577⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1944 70),Z2677⟩,⟨⟨Z735,Z4051,Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2815⟩,⟨⟨Z926,Z4136,Z926,Z926⟩,(R u96 Z1615 96),Z2358,(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z440,Z3412,Z440,Z440⟩,(R u7 Z1127 7),(R (R Z1824 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z619,Z3752,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),(R Z1979 u167 167),Z2694⟩,⟨⟨(R u1 Z795 1),Z4069,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2263,(R u117 Z2845 117)⟩,⟨⟨(R Z976 u148 148),Z4155,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1636 96),Z2378,Z3198⟩⟩⟩,⟨⟨⟨⟨Z161,(R u123 Z3256 123),Z161,Z161⟩,Z1003,Z1701,(R Z2429 u107 107)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3500,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1190,Z1851,(R u123 Z2637 123)⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R Z2033 u8 8),Z2768⟩,⟨⟨(R Z866 u2 2),Z4104,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1526,Z2306,Z2896⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u96 Z3308 96),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),Z1733,Z2467⟩,⟨⟨Z554,Z3599,Z554,Z554⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2659⟩,⟨⟨(R u7 Z704 7),Z4037,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R Z2063 u72 72),Z2791⟩,⟨⟨Z898,Z4122,Z898,Z898⟩,(R u96 Z1564 96),Z2337,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),Z1784,(R u57 Z2497 57)⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1950 70),Z2681⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4055,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1462,Z2154,(R Z2830 u53 53)⟩,⟨⟨Z935,Z4140,Z935,Z935⟩,(R u96 Z1620 96),Z2362,(R u123 Z3088 123)⟩⟩,⟨⟨⟨Z448,Z3422,Z448,Z448⟩,(R u71 Z1142 71),Z1828,Z2583⟩,⟨⟨(R Z628 u69 69),Z3773,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,(R u71 Z1994 71),Z2698⟩,⟨⟨(R u1 Z806 1),Z4074,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2267,Z2859⟩,⟨⟨Z981,Z4163,Z981,Z981⟩,Z1640,Z2384,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3293,Z187,Z187⟩,(R (R Z1028 u5 5) u53 53),Z1710,(R Z2434 u107 107)⟩,⟨⟨Z506,Z3519,Z506,Z506⟩,Z1196,Z1879,Z2647⟩,⟨⟨(R u70 Z677 70),Z4023,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u32 32),Z2040,(R Z2777 u53 53)⟩,⟨⟨Z875,Z4109,Z875,Z875⟩,Z1546,(R (R Z2325 u105 105) u125 125),Z2900⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),(R Z1743 u66 66),Z2476⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,Z1269,(R u6 Z1921 6),Z2663⟩,⟨⟨(R u71 Z720 71),Z4041,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1420 96),(R u57 Z2081 57),Z2796⟩,⟨⟨Z907,(R (R Z4126 u43 43) u107 107),Z907,Z907⟩,(R u96 Z1569 96),Z2342,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z421,Z3378,Z421,Z421⟩,Z1110,(R (R Z1798 u67 67) u107 107),Z2541⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),Z2686⟩,⟨⟨Z772,Z4060,Z772,Z772⟩,(R Z1478 u125 125),(R (R Z2164 u105 105) u122 122),(R u117 Z2835 117)⟩,⟨⟨(R Z947 u67 67),Z4145,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u96 Z1625 96),Z2367,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z454,Z3441,Z454,Z454⟩,(R u71 Z1150 71),Z1836,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3813,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1365,(R u71 Z2002 71),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1511 96),(R Z2271 u107 107),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z987,Z4167,Z987,Z987⟩,(R u1 Z1650 1),Z2392,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,Z996,(R u65 Z1673 65),Z2410⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,Z1158,Z1842,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,Z2016,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z847,Z4084,Z847,Z847⟩,Z1517,Z2280,Z2887⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3301,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u117 Z1039 117),Z1721,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3550,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u96 Z1207 96),(R u117 Z1886 117),Z2652⟩,⟨⟨(R u7 Z691 7),Z4029,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1407 96),Z2049,(R u117 Z2783 117)⟩,⟨⟨Z884,Z4114,Z884,Z884⟩,Z1553,Z2330,Z2906⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3323,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),Z1752,Z2483⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,Z1280,(R u70 Z1938 70),Z2674⟩,⟨⟨(R u71 Z729 71),Z4047,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,Z2126,Z2812⟩,⟨⟨(R Z921 u3 3),Z4132,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1576,Z2351,(R u123 (R Z3050 u107 107) 123)⟩⟩,⟨⟨⟨Z433,Z3386,Z433,Z433⟩,(R u7 Z1122 7),Z1812,Z2560⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,Z1322,(R u7 Z1976 7),Z2691⟩,⟨⟨(R u96 Z784 96),Z4066,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1487,Z2260,Z2841⟩,⟨⟨(R Z972 u148 148),Z4151,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1631 96),Z2374,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3247,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1695,Z2418⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,(R (R Z1184 u8 8) u32 32),Z1848,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z664 70),Z4015,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,Z2023,Z2765⟩,⟨⟨Z858,Z4089,Z858,Z858⟩,(R u96 Z1522 96),(R (R Z2301 u61 61) u173 173),Z2891⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z3305 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1048 117),Z1727,Z2463⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3585,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1225 57),(R u117 Z1895 117),Z2656⟩,⟨⟨(R u7 Z700 7),Z4033,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),(R Z2060 u72 72),(R u117 Z2787 117)⟩,⟨⟨(R Z894 u66 66),Z4119,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u96 Z1561 96),Z2334,Z2910⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),Z1773,Z2487⟩,⟨⟨Z578,Z3644,Z578,Z578⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1946 70),Z2678⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2823⟩,⟨⟨Z928,Z4137,Z928,Z928⟩,(R u96 Z1616 96),Z2359,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3413,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),(R (R Z1825 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z622,Z3754,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),Z2695⟩,⟨⟨(R u1 Z798 1),Z4070,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2264,(R u117 Z2846 117)⟩,⟨⟨(R Z977 u148 148),Z4156,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1637 96),Z2380,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3257,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1004,Z1704,(R Z2430 u107 107)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3501,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u96 Z1191 96),Z1852,(R u123 Z2638 123)⟩,⟨⟨(R u70 Z673 70),Z4020,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R Z2034 u8 8),Z2770⟩,⟨⟨(R Z868 u2 2),Z4105,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1532,Z2311,Z2897⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u96 Z3309 96),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1065 6),Z1736,Z2468⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,(R u57 Z1232 57),(R u6 Z1915 6),Z2660⟩,⟨⟨(R u7 Z706 7),(R (R Z4038 u43 43) u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u57 Z2070 57),Z2792⟩,⟨⟨Z900,(R (R Z4123 u43 43) u107 107),Z900,Z900⟩,(R u96 Z1565 96),Z2339,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),(R (R Z1794 u67 67) u107 107),(R u57 Z2502 57)⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,Z1306,(R u70 Z1951 70),Z2683⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4056,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1468,Z2156,(R Z2832 u53 53)⟩,⟨⟨Z937,Z4141,Z937,Z937⟩,(R u96 Z1621 96),Z2363,Z3095⟩⟩,⟨⟨⟨Z450,Z3424,Z450,Z450⟩,(R u71 Z1144 71),Z1830,Z2586⟩,⟨⟨Z633,Z3774,Z633,Z633⟩,Z1356,(R u71 Z1997 71),Z2699⟩,⟨⟨(R u1 Z808 1),Z4075,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1508 96),Z2268,Z2862⟩,⟨⟨Z984,Z4164,Z984,Z984⟩,(R u1 Z1644 1),Z2385,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u96 Z3294 96),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1032,(R Z1715 u2 2),Z2435⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,(R u96 Z1198 96),Z1880,Z2648⟩,⟨⟨(R u70 Z679 70),Z4024,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1402 96),Z2042,(R Z2778 u53 53)⟩,⟨⟨Z876,Z4110,Z876,Z876⟩,Z1547,(R Z2326 u125 125),Z2901⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),(R Z1744 u66 66),Z2478⟩,⟨⟨Z563,Z3611,Z563,Z563⟩,Z1272,(R u6 Z1923 6),Z2664⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R u57 Z2083 57),Z2797⟩,⟨⟨Z911,(R (R Z4128 u43 43) u107 107),Z911,Z911⟩,(R u96 Z1570 96),Z2343,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨Z424,Z3380,Z424,Z424⟩,(R u7 Z1113 7),Z1799,Z2547⟩,⟨⟨Z607,Z3694,Z607,Z607⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2687⟩,⟨⟨(R u96 Z775 96),Z4061,(R u96 Z775 96),(R u96 Z775 96)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),(R u117 Z2836 117)⟩,⟨⟨(R Z949 u67 67),Z4146,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u96 Z1627 96),Z2368,Z3158⟩⟩,⟨⟨⟨Z457,Z3443,Z457,Z457⟩,(R u71 Z1152 71),Z1837,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3816,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u123 Z1367 123),(R u71 Z2003 71),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z824 65),(R (R Z4080 u43 43) u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R Z2272 u107 107),(R (R Z2883 u64 64) u184 184)⟩,⟨Z990,(R u1 Z1655 1),Z2396,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u123 Z3242 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z997,(R u65 Z1679 65),Z2411⟩,⟨⟨(R Z468 u66 66),Z3472,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1163,Z1844,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,Z2017,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z849,Z4086,Z849,Z849⟩,(R u96 Z1518 96),Z2283,Z2888⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3302,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1041,Z1722,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,Z3581,Z527,Z527⟩,(R Z1212 u72 72),Z1889,Z2653⟩,⟨⟨(R u7 Z694 7),Z4030,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1408 96),Z2051,(R u117 Z2784 117)⟩,⟨⟨Z886,Z4115,Z886,Z886⟩,(R Z1555 u32 32),Z2331,Z2907⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3325,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),(R (R Z1768 u3 3) u43 43),Z2484⟩,⟨⟨Z575,Z3639,Z575,Z575⟩,Z1281,(R u70 Z1940 70),Z2675⟩,⟨⟨(R u71 Z730 71),Z4048,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2813⟩,⟨⟨(R Z924 u3 3),Z4133,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1586,Z2356,Z3052⟩⟩,⟨⟨⟨Z434,Z3388,Z434,Z434⟩,(R u7 Z1124 7),(R (R Z1820 u44 44) u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,Z1333,(R u7 Z1977 7),Z2692⟩,⟨⟨(R Z787 u72 72),(R (R Z4067 u43 43) u107 107),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1488,Z2261,(R u117 Z2843 117)⟩,⟨⟨(R Z973 u148 148),Z4152,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1634 96),Z2376,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u123 Z3254 123),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1001,Z1696,Z2422⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,(R (R Z1187 u8 8) u32 32),Z1849,(R u123 Z2628 123)⟩,⟨⟨(R u70 Z667 70),Z4016,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,Z2025,Z2766⟩,⟨⟨Z860,Z4102,Z860,Z860⟩,(R u96 Z1523 96),(R (R Z2302 u61 61) u173 173),Z2892⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z3306 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1051 u69 69),Z1730,Z2465⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3586,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1226 57),(R Z1900 u69 69),Z2657⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R Z2061 u72 72),(R u117 Z2788 117)⟩,⟨⟨(R Z895 u66 66),Z4120,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u96 Z1562 96),Z2335,Z2911⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3352,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1097 70),Z1775,(R u57 Z2490 57)⟩,⟨⟨Z579,Z3645,Z579,Z579⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1947 70),Z2679⟩,⟨⟨Z746,(R (R Z4053 u43 43) u107 107),Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2824⟩,⟨⟨Z929,Z4138,Z929,Z929⟩,(R u96 Z1618 96),Z2360,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3415,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1130 7),Z1826,Z2579⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),Z2696⟩,⟨⟨(R u1 Z802 1),Z4071,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2265,(R u117 Z2847 117)⟩,⟨⟨Z978,Z4157,Z978,Z978⟩,(R u96 Z1638 96),Z2381,Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z3261 u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1009,Z1705,(R Z2431 u107 107)⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,Z1193,(R (R Z1875 u5 5) u53 53),(R u123 Z2640 123)⟩,⟨⟨(R u70 Z674 70),Z4021,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R Z2035 u8 8),Z2771⟩,⟨⟨Z872,Z4106,Z872,Z872⟩,Z1534,Z2317,Z2898⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z3310 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1067 6),(R Z1741 u66 66),Z2470⟩,⟨⟨Z560,Z3606,Z560,Z560⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2661⟩,⟨⟨(R u71 Z714 71),Z4039,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),(R u57 Z2072 57),Z2793⟩,⟨⟨Z902,(R (R Z4124 u43 43) u107 107),Z902,Z902⟩,(R u96 Z1566 96),Z2340,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),(R (R Z1796 u67 67) u107 107),(R u57 Z2503 57)⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,Z1309,Z1952,Z2684⟩,⟨⟨(R u96 Z768 96),Z4057,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1476 u89 89) u125 125),Z2158,(R u117 Z2833 117)⟩,⟨⟨Z939,Z4143,Z939,Z939⟩,(R u96 Z1623 96),Z2365,Z3096⟩⟩,⟨⟨⟨Z451,Z3425,Z451,Z451⟩,(R u71 Z1146 71),Z1831,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3810,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u123 Z1357 123),(R u71 Z1999 71),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z811 1),Z4076,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1509 96),Z2269,Z2875⟩,⟨⟨Z985,Z4165,Z985,Z985⟩,(R u1 Z1647 1),Z2386,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3298,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u117 Z1034 117),(R Z1716 u2 2),Z2437⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3524,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u96 Z1200 96),(R u117 Z1881 117),Z2649⟩,⟨⟨Z682,Z4025,Z682,Z682⟩,Z1403,Z2043,(R u117 Z2780 117)⟩,⟨⟨Z878,Z4111,Z878,Z878⟩,Z1549,(R (R Z2327 u105 105) u125 125),Z2902⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3319,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1074 6),(R Z1745 u66 66),Z2479⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,Z1274,(R u6 Z1924 6),Z2665⟩,⟨⟨(R u71 Z723 71),Z4044,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1425,Z2117,Z2805⟩,⟨⟨Z913,(R (R Z4129 u43 43) u107 107),Z913,Z913⟩,Z1571,Z2345,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z425,Z3382,Z425,Z425⟩,(R u7 Z1116 7),Z1800,Z2548⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2688⟩,⟨⟨(R u96 Z777 96),Z4062,(R u96 Z777 96),(R u96 Z777 96)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),Z2838⟩,⟨⟨(R Z950 u67 67),Z4147,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u96 Z1628 96),Z2369,Z3178⟩⟩,⟨⟨⟨Z459,Z3445,Z459,Z459⟩,(R u71 Z1153 71),Z1839,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u123 Z1368 123),(R u71 Z2004 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4081,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R Z2273 u107 107),(R (R Z2884 u64 64) u184 184)⟩,⟨Z992,(R u1 Z1656 1),Z2398,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438325 ok2438325)
