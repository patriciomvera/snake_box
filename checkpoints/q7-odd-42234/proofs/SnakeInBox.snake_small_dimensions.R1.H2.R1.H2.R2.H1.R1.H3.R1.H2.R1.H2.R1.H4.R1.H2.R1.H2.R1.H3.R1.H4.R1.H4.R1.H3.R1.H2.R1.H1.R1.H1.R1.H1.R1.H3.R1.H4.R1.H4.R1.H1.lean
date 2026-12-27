import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2466176 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69826572574767) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 15301640199) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637226) (lf 121510599237781)) (node (node (lf 1302673) (lf 68726725247036) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228325409) (lf 105181121531399715726917660)) (node (node (lf 2080579607) (lf 3227925) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 16107044960) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 486444291670442020)) (node (node (lf 6241361941) (lf 3195245) (lf 6241361941) (lf 6241361941)) (lf 252231819058266134) (lf 15906513101) (lf 61030076801099))) (node (node (node (lf 1089541) (lf 1144046262788374734) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 12080021521) (lf 125906229436579) (lf 125906229436579)) (lf 4094074909) (lf 6308806678)) (node (node (lf 1319057) (lf 17114718431) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 139650057355316) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 18143619751945) (lf 3326245) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 119310502109321) (lf 6644359207)) (node (node (lf 2214846487) (lf 10200743941) (lf 2214846487) (lf 2214846487)) (lf 66524279136309) (lf 14027448523) (lf 68727060930667))) (node (node (node (lf 1368199) (lf 16175194321) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 15704342545) (lf 30239724199971) (lf 30239724199971)) (lf 1135011022429913244) (lf 423388948615282714)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3277107) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 12175328513094859710530) (lf 8121032777)) (node (node (lf 12819095703) (lf 786437) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 53331750395977) (lf 110016824881924623630434348))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 119856968712216) (lf 57727649128487) (lf 57727649128487)) (lf 69823216705583) (lf 53332555817037)) (node (node (lf 99516071190675) (lf 3293449) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 14227865684) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 5436448843) (lf 136904835899593)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 6107586627) (lf 139104127590605)))) (node (node (node (node (lf 548899) (lf 69826438324303) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 104466155389082) (lf 990910679573102740)) (node (node (lf 1433735) (lf 16980353213) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34088887451696) (lf 121510733455517)) (node (node (lf 3691175955) (lf 3227927) (lf 3691175955) (lf 3691175955)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3244399) (lf 10537361557) (lf 10537361557)) (lf 12819308727) (lf 8707854109071898132676) (lf 495455339819909162))) (node (node (node (lf 565253) (lf 62129856946257) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 12482723857) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 136903761928345)) (node (node (lf 1543675923) (lf 17114718399) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 8523620447)) (node (node (lf 252219172996677640) (lf 3309863) (lf 252219172996677640) (lf 252219172996677640)) (lf 97318524526761) (lf 8560262142083443769540) (lf 495453140192641062)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 31339772715033) (lf 13893198023) (lf 59930565189709))) (node (node (node (lf 79790579942186610048679940) (lf 16175145137) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 16643981329) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341815) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 117111478853827) (lf 139652943691934)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 1318945) (lf 15704342533) (lf 1318945) (lf 1318945)) (lf 136901614297269) (lf 101553310987325458780586000) (lf 132507057873101))) (node (node (node (lf 1417361) (lf 16712016089) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 131951596797976) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 105015911309487) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 3244301) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4899528771) (lf 811043)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524836) (lf 5436448837) (lf 136905372803241)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 34638576115739) (lf 6107586627) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597573) (lf 110621361578709332567638062) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094124061) (lf 990910679573102740)) (node (node (lf 1695919) (lf 8523726942) (lf 1695919) (lf 1695919)) (node (lf 58827026571307) (lf 116560312827956) (lf 58827026571307) (lf 58827026571307)) (lf 32989107322912) (lf 139103053717661)) (node (node (lf 100615582834835) (lf 3244315) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 468418346611146760) (lf 127558718357668)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 12819292327) (lf 6376005711) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 508967238281003088) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 14227767313) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 1794139)) (node (node (lf 1812127763) (lf 17114833137) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 131953610063926) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 6376087631)) (node (node (lf 119307280490633) (lf 3260715) (lf 119307280490633) (lf 119307280490633)) (lf 797232803100295312) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 3825639449) (lf 16040714439) (lf 68727060930661))) (node (node (node (lf 6198790635083801870468) (lf 811091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 4228309039) (lf 122060556427466)) (node (node (lf 29139004497941) (lf 3293443) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 13422559304) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 53332555735073)) (node (node (lf 10404369013426501156891) (lf 3309887) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661834773) (lf 120410416439491) (lf 57731139051561)) (node (node (lf 2214830105) (lf 16643981317) (lf 2214830105) (lf 2214830105)) (lf 101716973658265) (lf 132505178579145) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 16712016057) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866527) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 5302181955) (lf 59930162520133)) (node (node (lf 2214830107) (lf 3260753) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 7315497029) (lf 1117024664621449384)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 279256166205636634) (lf 51132995624981) (lf 7584211051)))) (node (node (node (node (lf 1335443) (lf 140203907735759) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 6375923735)) (node (node (lf 270353) (lf 69826371108926) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 128654940913716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 1135028616763637916)) (node (node (lf 819742003801809030) (lf 3178789) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3288719401) (lf 139653681234026) (lf 3288719401) (lf 3288719401)) (lf 119311039013061) (lf 7449944103)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 7449731147) (lf 129758144315562))) (node (node (node (lf 319495) (lf 508966138500743216) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 786449) (lf 2751782947) (lf 2751782947)) (lf 139100905971885) (lf 51133398278171)) (node (node (lf 5570256915) (lf 17047716088) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 109963645616186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 6789122479188201341064) (lf 3244337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691421747) (lf 58829979623499) (lf 7047258153)) (node (node (lf 14966595743) (lf 14227767301) (lf 14966595743) (lf 14966595743)) (lf 66524279119897) (lf 53331750412365) (lf 68727060930605))) (node (node (node (lf 368657) (lf 2089209) (lf 368657) (lf 368657)) (node (lf 819750800901554310) (lf 100065759117336) (lf 819750800901554310) (lf 819750800901554310)) (lf 8523341855) (lf 120960977551514)) (node (node (lf 83417800140907063963435012) (lf 3178761) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 53332622835744)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986900) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 87046200935750735069642768) (lf 17046683653) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1116994424628740264) (lf 696403) (lf 132507057823949))) (node (node (node (lf 385055) (lf 8389492828) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 116559507521576) (lf 128105521160357) (lf 128105521160357)) (lf 1144019321196232862) (lf 68725987057693)) (node (node (lf 1237015) (lf 3293455) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 138553095848026) (lf 7449468971) (lf 7449468971)) (lf 109964519030918) (lf 59930162274341)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 30239992635415) (lf 14832738507) (lf 61030211084363)) (node (node (lf 11476983971) (lf 14630469639) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 50583239802900) (lf 8523751535))))) (node (node (node (node (node (lf 548869) (lf 8523735147) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 15301927012) (lf 29140078338083) (lf 29140078338083)) (lf 104466222637210) (lf 119311307415701)) (node (node (lf 1433745) (lf 68726725247036) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228259873) (lf 105181121517887267174711324)) (node (node (lf 3691192343) (lf 3277077) (lf 3691192343) (lf 3691192343)) (node (lf 11879702695) (lf 16643981408) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 486445941139210276)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (lf 279253966913847318) (lf 14832738501) (lf 495455339820105802))) (node (node (node (lf 73733) (lf 1144046262788374702) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 8389107765) (lf 136903762026697)) (node (node (lf 1450129) (lf 17114718399) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 3615931174303144902723) (lf 69825498701915)) (node (node (lf 252219172996694036) (lf 3162407) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7583703085) (lf 139654620758136) (lf 7583703085) (lf 7583703085)) (lf 128106595131529) (lf 7449665575)) (node (node (lf 4228128799) (lf 10201636888) (lf 4228128799) (lf 4228128799)) (lf 3825655849) (lf 14027448519) (lf 62129722712141))) (node (node (node (lf 1630343) (lf 16175177961) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 15704662122) (lf 3154436131) (lf 3154436131)) (lf 1135011022429847708) (lf 423388948615217178)) (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 97926681079912863791333380) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3309875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 12175328519692063703115) (lf 8121032745)) (node (node (lf 14966579351) (lf 1089632) (lf 14966579351) (lf 14966579351)) (lf 94300641405253634983526424) (lf 62127843418185) (lf 110016824868412175078228012))) (node (node (node (lf 630829) (lf 2040041) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 10201333784) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705567) (lf 68725987057755)) (node (node (lf 117108257235091) (lf 3326217) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 6778806307)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 5167996997) (lf 136904835899561)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 34638710399027) (lf 745555) (lf 139104127590573)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 120960776315028)) (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 100067638165556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 34088887451680) (lf 139103053766861)) (node (node (lf 3691241495) (lf 3277079) (lf 3691241495) (lf 3691241495)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 360328107062231048) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 12416639143) (lf 1695823) (lf 486447590205374506))) (node (node (node (lf 1122437) (lf 62129856946225) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 12483436602) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810909) (lf 136354006204616)) (node (node (lf 1812111379) (lf 17114587327) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 12214599734) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 6510338079)) (node (node (lf 119307280507029) (lf 3162411) (lf 119307280507029) (lf 119307280507029)) (lf 132503030849709) (lf 7969930299079227113608) (lf 57181181886502)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 66524279136297) (lf 14966972619) (lf 59930565189677))) (node (node (node (lf 79791760533807327459983364) (lf 132506789224625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 16644186232) (lf 96218610196643) (lf 96218610196643)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3309885) (lf 50031738707987) (lf 50031738707987)) (lf 92484965266054652776169490) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 2214846489) (lf 15704563818) (lf 2214846489) (lf 2214846489)) (lf 101717107875993) (lf 101553901283135817486237712) (lf 132507057873069))) (node (node (node (lf 1679505) (lf 16712016057) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 136349643374616) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 105015911309471) (lf 51133398294557)) (node (node (lf 99516339658901) (lf 3260685) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 5302198343) (lf 7181459523)) (node (node (lf 981886983952629915) (lf 3178833) (lf 981886983952629915) (lf 981886983952629915)) (lf 103366442524820) (lf 6241787981) (lf 132506789159081)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 32439015923739) (lf 6107586579) (lf 9298226494919463764140)))) (node (node (node (node (lf 1204359) (lf 140203907735787) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8389107771) (lf 6376022087)) (node (node (lf 927837191354318982) (lf 8523726910) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 1135028616763703500)) (node (node (lf 100615985488019) (lf 3277083) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 129757741613220)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 12819292311) (lf 7449747535) (lf 130857723322570))) (node (node (node (lf 1105927) (lf 508967238281003056) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 14228267092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 52233044189259)) (node (node (lf 3422740499) (lf 17114800369) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 8523604059)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (lf 1080961229026328720) (lf 8560262142083443753096) (lf 7584161893)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 8120639541) (lf 16040845519) (lf 62129722662989))) (node (node (node (lf 7379382255801213173892) (lf 811059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 17046839422) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228309023) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (node (lf 3984766962290204688420) (lf 125357748158536) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 117111747322053) (lf 53332622934096)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 53328528777241) (lf 16644087928) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280873) (lf 941365585509941392) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 16711884985) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 100066832859176) (lf 101716168335497) (lf 101716168335497)) (lf 860289795624386718) (lf 68725987057749)) (node (node (lf 6641530511650192507012) (lf 3211535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (lf 581699) (lf 59930162520101)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (lf 1499191) (lf 7315628109) (lf 1117020815994978472)) (node (node (lf 3615787041520735256611) (lf 13422878792) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166205571098) (lf 46734814781461) (lf 69826572574827)))) (node (node (node (node (lf 1597587) (lf 140203907735727) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 10201735192) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 6308905030)) (node (node (lf 401425) (lf 2089199) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 131953475846196) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 1135028616360984732)) (node (node (lf 819742003734659206) (lf 3195173) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 7047012391)) (node (node (lf 8117414157133615939732) (lf 1187845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655861) (lf 6375989319) (lf 130857655943338))) (node (node (node (lf 581639) (lf 16175194349) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 1187936) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 52232909905995)) (node (node (lf 3025491222364862709779) (lf 17047716080) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944579064422562) (lf 116560715481146) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 8523604047)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 58829979639883) (lf 8121098345)) (node (node (lf 10671579287) (lf 14228168788) (lf 10671579287) (lf 10671579287)) (lf 3825541145) (lf 62127843434573) (lf 68726792429645))) (node (node (node (lf 630801) (lf 2039991) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 122060489179290)) (node (node (lf 83418980732527781374738436) (lf 3211529) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 53332488618016)) (node (node (lf 120407060603027) (lf 3260741) (lf 120407060603027) (lf 120407060603027)) (lf 252230719546621972) (lf 1053955576194228418) (lf 136905372803301)) (node (node (lf 88521290514576) (lf 17046741118) (lf 88521290514576) (lf 88521290514576)) (lf 1116994424628740248) (lf 6107603027) (lf 132507057823917))) (node (node (node (lf 647199) (lf 8389492796) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 119858042454056) (lf 128105521225897) (lf 128105521225897)) (lf 1144019320927797406) (lf 68725718556749)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 113263121064070) (lf 486445941139456068)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 34638307581975) (lf 15906480331) (lf 61030211084331)) (node (node (lf 93469629776035) (lf 14630838362) (lf 93469629776035) (lf 93469629776035)) (lf 105016045559963) (lf 46734747664404) (lf 7584211023))))) (node (node (node (node (node (lf 286739) (lf 7449960527) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 15704342535) (lf 55528357404707) (lf 55528357404707)) (lf 855787295844155546) (lf 121510330671253)) (node (node (lf 1695889) (lf 16980484317) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4094107681) (lf 121510733455565)) (node (node (lf 30238650327059) (lf 3326229) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819243183) (lf 16912449632) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 3394471143134332141588) (lf 3342701) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 105015777091751) (lf 15906480325) (lf 495455339820105770))) (node (node (node (lf 172037) (lf 1144046262788145326) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 12214255633) (lf 125905692598437) (lf 125905692598437)) (lf 8389107757) (lf 119311307448473)) (node (node (lf 1712273) (lf 17114587327) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 109963377180726) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 252215324504653832) (lf 3211559) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 7583703081) (lf 139654889193596) (lf 7583703081) (lf 7583703081)) (lf 119311039013001) (lf 60480119652422)) (node (node (lf 6375612447) (lf 11274616837) (lf 6375612447) (lf 6375612447)) (lf 3825655833) (lf 14966989007) (lf 62129722712109))) (node (node (node (lf 1122313) (lf 16175177937) (lf 1122313) (lf 1122313)) (node (lf 3691307043) (lf 16107044881) (lf 3691307043) (lf 3691307043)) (lf 1135011022027194524) (lf 414381199000682522)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 97926681115943859833552900) (lf 139652943790286)) (node (node (lf 1269787) (lf 3178809) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 113813212455107) (lf 7047028777)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 101717107974313) (lf 62128917192781) (lf 132507057873125))) (node (node (node (lf 9887797121271134814212) (lf 2040025) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 125354526933016) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672815) (lf 53332555816989)) (node (node (lf 99516339626131) (lf 3178765) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 876643)) (node (node (lf 120409073868947) (lf 3244363) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 6241755211) (lf 128108474212521)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 34638710399003) (lf 680003) (lf 9298240007368016167116)))) (node (node (node (node (lf 1204357) (lf 8523735119) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (lf 4094124085) (lf 118761551593620)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 34088887386144) (lf 139103053766813)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 468414498119122952) (lf 129757943210180)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 12416639127) (lf 5436465227) (lf 495454789460115498))) (node (node (node (lf 1220741) (lf 62129856716849) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 13422362641) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 136354006204568)) (node (node (lf 3422724115) (lf 140203773386943) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 125356540198966) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3195179) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849705) (lf 8560226109437932765320) (lf 60480119423014)) (node (node (lf 4228112407) (lf 12214255621) (lf 4228112407) (lf 4228112407)) (lf 66524279136281) (lf 16040714443) (lf 68726792478797))) (node (node (node (lf 79791760605864921497911300) (lf 16174948529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 16912449553) (lf 100616656707747) (lf 100616656707747)) (lf 4228341791) (lf 121510733373595)) (node (node (lf 46731190509587) (lf 3260675) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482805) (lf 129206375243971) (lf 66527500738633)) (node (node (lf 53328528793625) (lf 16107044869) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297257) (lf 101553901350691461298487312) (lf 139104127639781))) (node (node (node (lf 1286277) (lf 16711884985) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 138548666662936) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866551) (lf 68725718605901)) (node (node (lf 117108525703317) (lf 3293453) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 5302198343) (lf 7181459491)) (node (node (lf 981886983818403986) (lf 3211601) (lf 981886983818403986) (lf 981886983818403986)) (lf 101167217803412) (lf 7315529805) (lf 136904835670185)) (node (node (lf 3422871587) (lf 12214919222) (lf 3422871587) (lf 3422871587)) (lf 2287666513556575436826) (lf 1744981) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335431) (lf 132507192090831) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 17046683655) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504365) (lf 6376022039)) (node (node (lf 1187857) (lf 8523595838) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 12080382004) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 995415378645057692)) (node (node (lf 711652314142883974) (lf 3211553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 12282290327) (lf 5302214727) (lf 130857723322538))) (node (node (node (lf 73735) (lf 508967238280806448) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 52233044189211)) (node (node (lf 5570224147) (lf 16980582641) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 138550679928886) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 6376087583)) (node (node (lf 101715631349897) (lf 3178801) (lf 101715631349897) (lf 101715631349897)) (lf 1080961229026295952) (lf 1663051) (lf 8121032805)) (node (node (lf 10805829783) (lf 13422362629) (lf 10805829783) (lf 10805829783)) (lf 31339638497305) (lf 8781650092566125297862) (lf 62129722662957))) (node (node (node (lf 7379454313395251101828) (lf 679987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819747502366670982) (lf 92369177608216) (lf 819747502366670982) (lf 819747502366670982)) (lf 8523341879) (lf 122060556427418)) (node (node (lf 46732801155093) (lf 3326211) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 53332622934048)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 6509830173) (lf 16912449541) (lf 6509830173) (lf 6509830173)) (lf 136901614280857) (lf 1080978823360118928) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 102265856147496) (lf 128105521160359) (lf 128105521160359)) (lf 1144019321196298414) (lf 53332555767837)) (node (node (lf 7822122132367603810436) (lf 3244303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 647239) (lf 55531981545509)) (node (node (lf 4093878299) (lf 3178845) (lf 4093878299) (lf 4093878299)) (lf 34638441930775) (lf 14027432139) (lf 1117024664621220008)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 270248416591036442) (lf 51132995510293) (lf 62129856929871)))) (node (node (node (node (lf 1597603) (lf 140203773485263) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 6308904982)) (node (node (lf 663569) (lf 2089183) (lf 663569) (lf 663569)) (node (lf 10994736881380318609451) (lf 136351522422836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033746499) (lf 1826911)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (node (lf 7583703087) (lf 138554572243056) (lf 7583703087) (lf 7583703087)) (lf 114912455598217) (lf 7449894983)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 7449731143) (lf 1941613))) (node (node (node (lf 1122439) (lf 16175194345) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 15301640209) (lf 3154452519) (lf 3154452519)) (lf 851282596235411612) (lf 52232909905947)) (node (node (lf 10134659219) (lf 17047683312) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 8523603999)) (node (node (lf 7969822190145161576596) (lf 3162419) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187619) (lf 58829979607107) (lf 7584161865)) (node (node (lf 12819095707) (lf 14630469637) (lf 12819095707) (lf 12819095707)) (lf 8120639529) (lf 53331750412361) (lf 68726792429613))) (node (node (node (lf 368645) (lf 2089143) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148511) (lf 1810525)) (node (node (lf 83418980840616371454885892) (lf 3227913) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 139651399532616) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 827491)) (node (node (lf 120409073885339) (lf 3293509) (lf 120409073885339) (lf 120409073885339)) (lf 270245118056103956) (lf 1053962173263995074) (lf 132506789388489)) (node (node (lf 88521290481808) (lf 1187847) (lf 88521290481808) (lf 88521290481808)) (lf 1116994424628641944) (lf 5704933443) (lf 139104396091597))) (node (node (node (lf 647215) (lf 8389361724) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 11275075624) (lf 128104984289417) (lf 128104984289417)) (lf 4228358193) (lf 68725718556701)) (node (node (lf 1677910035) (lf 3178773) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 15301640288) (lf 7449468967) (lf 7449468967)) (lf 113263053914246) (lf 486445941139456036)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 279253966913945638) (lf 14027432133) (lf 59930565173323)) (node (node (lf 1351717) (lf 786439) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 50583239688212) (lf 7584210991))))) (node (node (node (node (node (lf 548883) (lf 7449960495) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 103366643761306) (lf 120960776315076)) (node (node (lf 1302663) (lf 16980484285) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4094042145) (lf 139103053766869)) (node (node (lf 2080563219) (lf 3162391) (lf 2080563219) (lf 2080563219)) (node (lf 11745452199) (lf 17046683744) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 15906611405) (lf 4058770143806306730026))) (node (node (node (lf 303109) (lf 1974385) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 12215001142) (lf 125906229469349) (lf 125906229469349)) (lf 8389107741) (lf 136903762026649)) (node (node (lf 1204243) (lf 17114718431) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 116560447045686) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 6510338127)) (node (node (lf 252219172996694024) (lf 3227943) (lf 252219172996694024) (lf 252219172996694024)) (lf 91882494582086001678942224) (lf 128107668906121) (lf 60480119652390)) (node (node (lf 2080595991) (lf 11275378728) (lf 2080595991) (lf 2080595991)) (lf 8120639543) (lf 16040730831) (lf 68726792478821))) (node (node (node (lf 40134926082057) (lf 16175145169) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691372583) (lf 16107315312) (lf 3691372583) (lf 3691372583)) (lf 1564735) (lf 423388398255423514)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 139652943790238)) (node (node (lf 50031738724379) (lf 3178813) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 8191210140627843104918) (lf 15301910628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974297) (lf 62128917192777) (lf 139104396091627))) (node (node (node (lf 1286289) (lf 2039993) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 128653061865496) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 96114251522628260181950494) (lf 51133398294605)) (node (node (lf 117108525670547) (lf 3195149) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 4899528771) (lf 811075)) (node (node (lf 837756402579759250) (lf 3260747) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 7315497035) (lf 136905372803273)) (node (node (lf 3422855203) (lf 11275395112) (lf 3422855203) (lf 3422855203)) (lf 33539064487963) (lf 679955) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335429) (lf 8523735087) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 4094124077) (lf 120960574849172)) (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 25841543503907) (lf 109963242962996) (lf 25841543503907) (lf 25841543503907)) (lf 34088618950688) (lf 139103053717709)) (node (node (lf 87421443301523) (lf 3195163) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 468418346611163144) (lf 129757943210148)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 5436465223) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 62129722499121) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 13422960712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 136354006106264)) (node (node (lf 5570207763) (lf 17114833145) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 128655075131446) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 101715094446217) (lf 3244331) (lf 101715094446217) (lf 101715094446217)) (lf 132503030833321) (lf 8560262138234951729288) (lf 60479716769830)) (node (node (lf 6375596055) (lf 12214902838) (lf 6375596055) (lf 6375596055)) (lf 3825639465) (lf 14966972615) (lf 68726792478765))) (node (node (node (lf 110512261243017) (lf 8892402629997261095088) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 8523341883) (lf 122610245001371)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 119860189937736) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 129207314784459) (lf 66527500738601)) (node (node (lf 6509830175) (lf 16107217008) (lf 6509830175) (lf 6509830175)) (lf 136901614297241) (lf 132505178595529) (lf 130307900350669))) (node (node (node (lf 1417349) (lf 16712016089) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 139648178307096) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866543) (lf 68725718605853)) (node (node (lf 117110136316053) (lf 3326221) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 14630518874) (lf 3288719399) (lf 3288719399)) (lf 598087) (lf 1876069)) (node (node (lf 1286173) (lf 3244369) (lf 1286173) (lf 1286173)) (lf 103366241058964) (lf 6241755205) (lf 1117024664621449416)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 279256166205636650) (lf 51132995625029) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 132507192090799) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 5570617367)) (node (node (lf 139273) (lf 69826371108926) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 1135028616763703452)) (node (node (lf 819738705199775878) (lf 3244321) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3288719405) (lf 138554169589866) (lf 3288719405) (lf 3288719405)) (lf 119310502125705) (lf 7449944135)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 855785096552431766) (lf 6375989323) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 508967238012370992) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 14630920282) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 51133398278219)) (node (node (lf 3422773267) (lf 139654890193136) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 139650191573046) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 119309428007049) (lf 3211569) (lf 119309428007049) (lf 119309428007049)) (lf 1080961228892078224) (lf 50033081294923) (lf 7047258185)) (node (node (lf 12819112095) (lf 13422862408) (lf 12819112095) (lf 12819112095)) (lf 66524279119913) (lf 1712209) (lf 68727060930637))) (node (node (node (lf 237585) (lf 6577340466) (lf 237585) (lf 237585)) (node (lf 819750800968704134) (lf 98966247473176) (lf 819750800968704134) (lf 819750800968704134)) (lf 8523341871) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 131954818023496) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 436900847076114464)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524986916) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 6509830169) (lf 16912523388) (lf 6509830169) (lf 6509830169)) (lf 136901614182553) (lf 1080978823225868432) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 68726792364093) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (lf 1144019321196298398) (lf 68725987057741)) (node (node (lf 7822230220957683957892) (lf 3260687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 57731139018789)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (lf 34638307680279) (lf 13758980293) (lf 1925227)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 279255615845777434) (lf 50583239802948) (lf 62129856929839)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 11275477032) (lf 125905692565667) (lf 125905692565667)) (lf 4094074925) (lf 5503500310)) (node (node (lf 1187977) (lf 2089151) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 138550545711156) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 6510338139)) (node (node (lf 18143619768329) (lf 3309861) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288703017) (lf 139654083887216) (lf 3288703017) (lf 3288703017)) (lf 128107668906181) (lf 7449894951)) (node (node (lf 2214846491) (lf 1187973) (lf 2214846491) (lf 2214846491)) (lf 31339772813337) (lf 7449862223) (lf 62129722712165))) (node (node (node (lf 1237127) (lf 132507192074417) (lf 1237127) (lf 1237127)) (node (lf 3691323431) (lf 15302008932) (lf 3691323431) (lf 3691323431)) (lf 1135011022429913260) (lf 423388948615282762)) (node (node (lf 10403094675) (lf 16913465584) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 12483035194) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 105785658228184424664121374)) (node (node (lf 7969822186296669536392) (lf 3195187) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187603) (lf 12175256455500821782594) (lf 7584161833)) (node (node (lf 14966579355) (lf 14630821978) (lf 14966579355) (lf 14966579355)) (lf 8120639513) (lf 62128917192783) (lf 110016382146554406048989228))) (node (node (node (lf 368669) (lf 17047683254) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (lf 69823216705591) (lf 53332555817045)) (node (node (lf 86321931657363) (lf 3260681) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 119860995244116) (lf 12685025453) (lf 12685025453)) (lf 8412670170696942895236) (lf 7181475939)) (node (node (lf 102815008776339) (lf 3342661) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524872212) (lf 1679437) (lf 132506789388457)) (node (node (lf 88521156264080) (lf 1105937) (lf 88521156264080) (lf 88521156264080)) (lf 1116994424494424216) (lf 5704933395) (lf 139104396091565))) (node (node (node (lf 9961593105864873607174) (lf 68726725247036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160329) (lf 125355600674856) (lf 128105521160329) (lf 128105521160329)) (lf 4228358177) (lf 105180088500219139439820828)) (node (node (lf 30238650343447) (lf 3195157) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 15704342624) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 468429893160960036)) (node (node (lf 4093878293) (lf 3178861) (lf 4093878293) (lf 4093878293)) (lf 279253966913945622) (lf 14832771277) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 1106016) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 121510599237829) (lf 69826572574799))))))
set_option maxRecDepth 524288 in
private def p2466176 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25406480d316b90ea637b8a1f097a28cc3138a1b008e28ec25884bb0df208345118201041607f452186df0752216c5138c83190a0da45278c89886628ac643c34110ad320e0eb8c82990b21ec20583688753189c50d8a3b13ba266c04a85e70016230446188e500ca074c50d83a91903216c51343a987523202641c3990792289c640c103024d31fe36f879f0e8e1bea63ec1d101a2048a63dc00b124a23164ca88c498e707545b5cb6b00fd319e1668b59858e1222469c06516b2248a465c1030c3d231e16682c709211bde52186df0dee291c3cf87f10e66096c0fe89dd1336028c04f80950df61c9c3928831106608d40f184950ad214042c782c70502232c1cc8a2304220f441e289191236247c50d8a271186231c4698c671182236c4ae800b009a13040648124924f171c41848cb84b627744cd80a3013e02543938725106220cc11a84950ad214042c782810732232c46388c511ce255c005806509820cfc06685df06b2060c2fc48cb85de277404a88f3124a01fc124845302161ca619c837e8def07f452186df0dee1ca45118207041e31cc529880304b627744cd80a3013e02543938725046a0a143b58a2f09d213b4448889305f606c403f88f311ea231c46588c5125a258c493800b04920cfc22f8857053217ac63bc78d0f0a159c29f4c7391622e4c5274729948631cc36f86ef014a028c04f806b00d20f145138c7914a622c452787eb0f4e31dc37d8a2f095a1dac2968285109e139411a87ef0e5131e64018bba98ef0f145138399104e096c36f89dd133602543d3887910f61bec2b78427084a019461288e511ce201c40288c3118e23c449b807f064e28ec63ac1cf08a6123a639c6df0146027c140828b046a1dac5178c7189de1caa637c3d3051531b606883588def07f4051809f0e621cd439b86f70516292c51783d30c4618a45118a3314362f4e06a8bd298d7075c36c4c69881a122a633c9dd1336025407d80ff168531961d9833b081a0d5a631cb89144d31864588a4698bf23940324c5d8bb2316e06a85f898b31d346264c57867e2d8a62ac893088e10025b1c8c316c5314e277861a98a3108c43e4c4f81aa0d62626c4bd0df5225e227889692c3264c4b04441894e15dc270443f888201c421f4c4b8b0215f43864c498b06136a623c58309c1311638889c69887011c0944b718d1a2dc2620c24b050d30fe3ce870c987b1a7c36a4c3b88be2f8261cc9c90f4e27125ddc45511252e9e5dd89d1174e216c1cd89ac974f27445d389a8906b1e7441a4bbb93a22eec5d38c23135130de3548c32986b108c5e14c3388aa22525d3cc0313420f546198ba7186130ce3138c3197ae26e25d3c99b004203bc5d3836b185f0b8c1b64c03980627441df8c2a985b2f144e2494f91ee262c4a74c2b8046009409481d7138130a6113875f0e1d306e21d84391835309e372873b184b13bc3924c23804e00946054c21844e1d7c60fc7c50e1d2fce2c88bf2983b1c4c302836e98371f7403b48fb88aa2f2246bc07f11ae23ea60cc48f105a1b6260bc41907e130562e386d89827178c34f86409823059432d4c0f90aa17ea606c80d1121302e19c835a9813171c2884c078fb201da602c4d70e192fc63ee8bf09807040c5dd4c018ff22ffe36e872497fb1b743954bfb8dba1fe4399872697f311b42014bf7861a024a5fac6ad0db22fce2c9889097e31f7c03b4bef89ae1c425f6c8030e5d2fae2698606921b264c4864be9838a11ea5f3c8950b3e224a5f2c07f029e23cc487c995121d2f8e3d8873317452f86354889497bf186c2ce88908fff1ffc4484bdd8d6622525edc43308052f661b2871297af00a40128bd297ab089c3b2870e97a717642fd4bd1882621f25e7c4cd0c0d2f363f18076975b00a40128bac97971a8c44a4bc98ff2224a5e2c6dd17892f1e3d889c4978b00a401386fe9787198c43e4bc189da1c925dfc6dd0dfd2ef64c889269777216c4d64bb986762ede013802506b52ed626b8532976713d430d859f0e492ec62f186b1175f13d430d4bad8bb617ea498c913131624c25d5c33b08320d5a5d4c339073a0d6a5d3c60b0c1a0dac0cc858300ed2e9625e86fe97471b7437e4ba185da0a625cfc7110e1e16143ed8076973b1c44387858509b52e6e158879a97331b7c3cf8784972f07f41b74b958dbe1e9c3c14b938f4e2d1a5c8c6df0f192e3e2bd82db00ed2e362bd8658971712b42fb4b89821604245a14b87818a17e25c2c1fd0e252e0e062835a970306642014b7f88062df60e2865496f7059432a4b7982060dfa5bbc4bd0bed2dd611f837c96e71c4c386876304552d6e005820f16b52dc6345807696df10dc5a84b6d8f2a1e6c173857b00ed2dae4798b6980ca231c4734b678fe21c9a5b2c8c3019e2d8e460800a96c3155c3cc4b5f81ae2d760058b5b80ca23045acc99311c92d5e3a386fc96a72d4c4784b5592c22d4e4c9896a96a31f543e98076969f15545a6c6c10ca12d2e22f889296931ec45a3c42310f52d1627b855109552d0e12282471683002c03f88c5132a23ca59fc8f300fd2cf62538792967703bc3064b3989ae2cde1138710966b1cec54d4b3396562cb41d3822716630ef45394b2f8e762b9a596c39906d22cae1d383b315152ca65948b0d0e662c6a594c7350e762c2a593c02d017e06240b3808100ed) (ReplayFast.packedGroup 6 0x286c51d865d1a871a7c6714d418ebe287a69fc6a31a7b178c30e4d3b8b8e34de0eb86da9a5f03e430e4c6199e23182696c89f0751325e00d8165196130762958a2e8753216469680a3013e020c4f0806b00ce267c52583a91162293c34c869b183a204c42e84010806289c158864d02ca007c12c87930f3a210c3e28a3f0e6a1b7437e86fb03fa12b414284ab143e139464b4c1d8802290c32e808300d20ad40fb887918a21e743d38a23183a28fa1d4ca4b1a5a1974052809f010a020c4f08069148e226c20084030e7634bc69b8a43056a1fc4372801d03ee13f469c8a4f110a1a1c51985d9184e17dc51784ad0e2614ac51f83a90f3e1bf269cc7a110f134de696840311361004697864d0f2622145278d358f3a34ce32e88789a63089c1ee4d2f8cba0214041808100d601a403381690032006c15a85590f261e744428879149d34b64448a4f1a57102c6914d2990b2292a693c5e319b534963ce870e9a47197443e4d119a2204ea690c41910f9229e45387929a3f102c43e4d1d9026346e3728a429a331ec443c4d1790a61c9a68ac8250f25344e07781429a2318142954d0f8fe2343637287249a170ce41ab4cd589ca3352680c0c51a013426074836e9a0f0f741b64d0588fe1b52681c3d901de0f72680c4ad0c1933fe1068ba299fb100c5154cfb8fde224267cc79d0df533de3fc889099eb03541ad4cf3847e1c9a678c5c70da51e0631f8857112214d43c087ef0f26290a677c085010233b644e86c899d710341f84ce989ca186a673c5d918a533960628cc699c7075c36a4ce1841a0d7a66fc23f064a09aa66ec5d90c39336e081861c99b30c944194cd78bb217da66ac7ef0e49334e3f9889099a313942964ccf8d0e1942665c447112932160eb81288fd70ea452180c50fd6286c6658a33190a18a451785d9097a17ea642cc85147533163a68ba4990b292c52183a90fd6286c6428a4f0e6a3312666c4ad0bf5331636f8cc49997321452786df0c4e18945258a3b145e1d34662c6fd0f3e291c4588a5319771aa465a4cb98816222a642c6df0f4e329451986270c4a292c517874d0df91fae1d486ef00d601a465c8c85149e1fac65d8a4b198a1cc451d80a5014621e43398a330c4628bc3a48a47109e22cc664c7ef195a294a663c5d90bf1331652186df07521bf2661c1cd0db13306032853f12c22392642ccb90752290c36f8c85115e292c4588b57148d32fe4578a4a990b294c5218c85146e28ec65ec6a3196b200c4484c85990a0474377808500d601a4033899f147632f452588b50fd2222c0eb865d0c0232d265eccb9075232ee52186df0e6a1bf265ccc85023a290c042806b00ce267c3ce87a7149e28ec0eb888b0cba180434a8cb58daa03d434e801b017e32c62ad865a9957113c5e54c859486102c6428a4b19621e9c3cf8a4f148e32d42198a2b195632de4588a5299570efc2278cab091532d66428a4b081603141d48cb499633214525840b018a0ea46588cb594460ee41af4cb194861b7c1b283630dfa028c04f87310e9e0a2c50f4c859476102c6428cb1148532ce4018724996322d44578a4714a632be3f98cad8d522242604c4bd1811326e1a0837e991f171c41c487f90061c9a37bc65d0c1d0ea652186f7143e323c1d4887f14360834511840b073232645278433145632ac2458491089e0c94644cc6114a521fe205820d14461b7c64d83c7144e102c1cc81fd191210cc42a8a2b08920df412e848887531bdc50f887f041a288c0fe83a91436322e077836e87531bdc50f820d144607f41b78c8f073203141d48cab025124f625d86fa919f12c42f0c4e70a190ea637b8a1f041a288c6478a430752292c43f874f07320314656810301fa03a4300820104161b7c37789dd13360254131811f1476322c247893d0bc2293c657885711ca230e2f28b628bc317b452189dd1336025443a8cb10daa1b640c1856b00ca239447588c3119e23044a48977001610b434185e107ca14f43234cb180d601a43548a53111622c43f4493d888e290c4ee899b012a0214040806b00ce0f8c515834b127a250446188cf11ca251c466800b0926156c657842d0306100c36a81690d3a1942657c6df0f4e109c37d88790ade0192656c399024632ae0eb8a3a991f1bdc50f820d144607f464783689953040c653c44906fd323e0fe86f7143e0834511887f194e286c1d48a4b191e28ea653c0ef06d9321664d8a4290ff0ea452586f7143e1d3c1068a230402082c5218a33191a28ec36f8a330bb207f43168c850bee17e437c80c506da0dbc644840b10fe293a642c6df0bb227744cd80950ce619d4527806511ca230c4608c89190a0da425b8433001628ac1a48856991304cc1e3836f1912289a652ca3b194719cc43c4ca18cba222a64fc4ad0c1d32763ce888a9937293c64cc7a710f5325e11f872a992b17ec649c675192317742ef8b5c991f320c2058c8a991b1b7c3d484bf0df5322e1e081d70922098c09443a98dee287c1068a2303fa0ea44398c851466188c517875114861b7c37d87a70f3e293c45a8a46990b17642fd8c83818a0db21d4c6f7143e08345118201041607f452186df13ba266c04a8067133e0ea451786230c5228cc51d8a1b097e12dc2ec8c830bf219d403288e51186230400580a701ea0db41e48a27068a215a641c9dd1336)) (q (ReplayFast.packedGroup 6 0x389e0c0887c91e323c403f4e2585b60ad2686c4ef1a19388e33c842b10f9388643d8879085610a433b80649c3f0bfc17e837c9c3b1abc44a40d181a210ac1ac4e1b83020d6270cccdb10aa0e0270bcca10db523b6032897b11d938563598e138bc6186a708c8510df5383e3ce87129c1b1e8443d4e0b8cc62b7a704c4ad0a11381e19c8103073e0e02702c67710f1380e36e8ae2929f253c03f4e0191b62316462800a92bb25ec4ae4dff8cba19426fec6631a7125664c889589bf70bc4177837c9bf3102c2004df792da255e4ca89569beb1e7c5724df383ee08c26f8c04f027137be3d88dd89bdb07e42004deb856a10026f4c04f0c5205026f3c66310f137960818a5e9bc70b5c2004de1848a1ba43934b538b962d4c03f4ddf856210026eec1fd06ad376e2728dda9bab37543924ddb8b6e14aa6ecc40b10f5375e2f18ade9bab214430f4dd389aa1c326e8c4090802062c5b64dcf80fe23c446c4c078f3a20e23f3c7db180d1f963f280750fcd373603f88f11269372e3a58cd89b930d0422f83f088ef01cc03887e888eb11dc04684749b8f13bc3104d7b8cf235ec43e4dc58d7a22526e1ca7d16022c1c55f8325089e12226e0c6910d1e01da6dfc6a70db236f62c7861a9b7701cc03a843c9b73071423c4db78f4220c26dac7350e5536ce1b68369032a03d26d8c41315852e765ce80310e2136be1a08dad88920df26d5c21b0e1d2fde0208bf69b5300b4018860c9b4f176c5bb4da585be10f26d1c33b06722a8a6c2ca0f012523c64c988f09b03129c2ad4c1b938e306c54b4c63805a00c430749879326261a485c88d11710ea63c08687146617646ad8a3b149628fc4ee80951336197439a86dd1b0218b408e83a90bee12dc2fc872517661cac30f861b05fa2e2405486ab11cb01fc08688f71316242a1d4c4e50f021a1c6ad865d149628ec6c0862b0c5a28fc51985d9014a027c2fb84ad097e14b42fc8c6314a622c432e8d5b0f0228ec3438a330bb2292c6c0862d0c56139451f87350bee12fc04f80a5095a14b42fc8c6314a6031427984f50dba277405180951336291c3b883a90c3a1aac6d18727046a36946d3828103fa1bf43da806511ca264c478807f063a20dc3678d849b4f277404a899b07960f445138a23019e2d0a6c2c2350dba1cd44ee80a3013e02544cd828103fa1bf43da882f00ca23944c988f100fe0bec247848d0766102c6c24da593ba02544cd80cd1686367a6d1c0c50e6a277404a899b0ffa01fc479899511ce368c36d8829105a2e8c0fe8da500ca05fc06b849114460e641b64da583fa028c050809f118e0e641d3813905020e545134da3812a266c36781d500ca1ed419188388753031451d84f309ea2774050809f012a266c32e80f90c3202a409c86d507320f2c1e881cf144e288c19c8b4307520df2631c0c5149628fc27984f5023a1b7439a89dd0142027c04a899b0d52187436986d501f202a40e781d50272368c52387710ff20f2c63187269b4713fc36e89dd012a266c413876b0b96287c4b5896d1326265446088f111ce23fc005807f00ca036411c8207067a0a3c0f94da186760d5a6c0ca3f1466360452986dd0e6a17644ee8095133617dc25684b7183a2ecc395861f1712367e42e8a269b3b22bc5294d818bb21aa430d8b8b1839356e6ad88af1b01365e25e85089b03294c6c08a470ff236266568a3a9b0322d46adcd5b148e360451d865d1b12189c50d88b314a61aa46714d9386722de26c4cd5b148e365c6ad8a470cba360451d8d890eb602940518d931b37213c6ccc7ef1959364e3e28cbb148536265278a3f1b121b746cc8a2f09de364c3924d998ece35b26cbc8b314a536563d388789b131cc439b8d889b271fbc05280a310c6213c6c8c79d10f1356e6ad87f91b05363e3ce8d8d864a20e26c5c65d17a1360e42c8a529ab7363451784ef0cba293c6c08a3b10ca362c3928d5b10c6360a6c6ca4f1b0221946c58d63147e1b743d88d8d183a12b437d4d8d8dba360443287251b171cc439e8d899ada28ba60ec0a5013e13942778c1c9b0f1ccc37d4d5b90f21ec46ad8a3e9b0b0dac5114d838dba21e461f8a3e9b03019c035869a9aff102c4404d638c46358a6bec8550bf135ee0bd86d49af31b944018cf29aef006c0608cb09aeb1fc43924d738fde1e526b8c4bd0bf9344622388928753111c22483a9145531863f88a428f03019c035869518c228dc05280a1013e197451d8781148e178c34f8cf11a8628bc50d861b0c3a139407c8d109adb029404f89e1010a14c429984c909f91e066b68a370cba222444288b10f0135be61b8c8098031ccc6004d6d80ce01ac34c4d6b808e09a26b4c0470a19359e3f788929acb34b45e88a2a9ac71d845da4d618bc6314a3c0ca530d66178c3c04d5f89ca33f62f1869f0c351e063c08641112a051422383e919f92ed6052809f176935763fc8d509ab712b426b8a2f1ab31cf46abc4ef1aab171c2844d538d3e33c26a8c6a31121353e22788929a9b1e7c6a5c6df0df935261bd872c9a8f0dfc5c4837c91eb23d403f4d1d8fde34746124d4589de187a69fc0c501f204e2630ca3700ce01ac32e8a3b0d2a1a646a28625145e1a7c69f8c6114a534fe08e8d3f0cba178c34f8be1035a224417f89dd012a18fc320861b0b2a02c403f88f71316242c619810c9a8b) (ReplayFast.packedGroup 6 0x52c5ae4edf920223a276ec57318bd3b6e04e80990db13b4676886409db32bf434f8af0946f28dc00b8013002a25c276bc4c31dab002c4af4ecb894217e42fb80cf0a0215a47654ed38676215a75ecebd02993b4630e86dd034e215c0a6833d11922442767c1a1016205c40a64ecd8f560b4a765c4c312aa1ba45b14ec98676215c1ad8da10dc21b8c06b80cf082a2d8c62f8ec78ce23b1625f85f69d871b7442b4ec18d3e2a4a75fcae10d3e2b7a75ec90f167d3aee1de83b314e13ae675c83ab076e2a2a75cca71074229ca509c40d14253ad675a8eb78d521acc5774eb5960e1a7c57d4eb386820df2758c2a30f2d3abe581866315ed16962d285af0a613ab61588dd09d5717142df8b6a9d532b0c753c44907e13a963f887848a33146428f884e9d47262c64c89969d43040c3104e9f9d3e29cc1e08a589d3f0eb41d58a549d3b2abc3d38aac9d372c1c3318afa9d332c443a78a889d2f1f9c03b8e9589b21c4a749c30b061e07ea748c2b11c561e52747ce2b0f253a3604885ab0f36280c1594e8b8b5e16ac2554e898386046243fc6e510fd3a1e57f866315e539d673a8e85889e225273ece7d1d072c643d38b109d031fc43c14e7f837e059a73ecb191ce22c4273dc6dd1cf31e9c37d4e778826326273acc33154539ce4cb898b1ce31b7c37d4e599cb22c4c3d38b0a9cdf117c44a4e6d8b662094735c08d0d911b1e017802d06d91b16363808f0d8939a604580870d91399e41e88430f253996269852a9cc713242954e618386046a72fc7f115fd39763a587551619015604f80549cb7396c53983a514a9396e1dd83a314b139663d087b11611395e57e866315e139565568e431515394e53081031551394672086990c0d390630681970c0d33be67786851c81393e4b8866313c138fe00c8e3e9c9b01cc0b34e4b8dba392611f8e4790ae1cac30bc6170701391638989fb83ee27ea721c20d175539063248689140601da71fc0e91be70db41b582e30459285e0d088f094270cec1d78a0f841a0d5a505c44907461222503c5570955280e3c982db0f3527fe0eb83bb092127ee16b822a93ef0d0422483a316e927ce1058ba293db0ce472049eb8e6a2f1200fc9cf003d279e4dd89ec93c726bc4f549d793ae279a4f0c9c313c5277e4e989e0937f276c4ef49979396265a4cac9b71329264e4d589929323268c4c8498b938e262a4c0c9a7130125ee4d9897a92e326fc4b84967933e259a4b1c99d12c500f6015803c8067266401949538042254a4f8c02f1be5024e1808e3e80ab00ac02a405180560142029c02b00a5012e04b804a8093025c024404d812e0132025c0350095012601a8048809b00d40264017802e024a00ac0150125004e0098092803f282c00f49ed93ee007a4f5c9ed003d279e509801e93c727fc00f49e1941e007a4efca17003d265e503801e932b27cc00f499393d6007a4c8c9e3003d262e501801e9303279c00f497b93e2007a4b8c9fb003d259e4f0801e92c7277c00f40898112007a043c087003d010e021801e8083010400f403d807a007a019c033003d254e4cb801e8117022c00f403f807e007a032c95300c9002e4a9800a9243254c49048e392a6238a482c953120901fe4bd807e91a325ec46848e192f62382475c98b11d523564c588d4919b262c466495b931625c24a6c98b12cd250e4c5895a91bf262c46f48c99322232248ec991123924264c889089203264448048dd9322237247bc99511ed25064ca8980927f26544b1492d932a24b248dc995123523fe4ca88fe9257264c4a64923932624aa483c993124523e64c98906869725041a548f7927e0d2a477c943069501fe47c807e91d723dc03f406591de0192474c8e900c9235647580648017235400548d191a2002a466c8cd00152326464800a971300dc5c44b4380722d0a460c027118136d636e8db498371f5c60d4c7d876231f2613c7f1184d2fb63728bec9bd30f5c6f44cff8e7233fa611c3a118450c9e04d832683b302640ec40db804a036a06ec02501b9085601382148423009c1084213804e084a086c0370219092601c8248898700a426144c180521302262c0290989172604e85c88097008c0254049804601222e6c09d0b99172e04e85ca809b008c02640d9804a03626f9c2d71be538fe0518e3e989300c46244c478062311a27ec04309f913e602184f889f7010c27d44df8062137a02ac03d00a9175e05285d68ba702942e945d5814a1752079c02d01e503d601680f481ef00b407b433181460cc219ac0a306690cde051833683bb02840ee4051807a01420efc0a103bd014e01e805297430afc5d04115807e045208cc03f0231045e01f811684af010412b411b807e046a26dc03109b50cce0518332846700bc11941db8142076a12ac04104a90966020825884a7010412944e18062138226ec03109b9138e01884e2846300bc118422d805e08b2117c02f045d08ae017822a9b0315dc6c0444180621102460c6dd0dce1ba400582131182264c48c4e4190a60d0c10886fc9c7f0b541994e3d83ae0ec42454e3b83321a6c71cc075088938de2aa86509c6b15543c94e338aaa16d2710c04f028523ce3c7865891cf388c404807f11e626544738e210f5e1eb40324e3189aa1c52717c7cf0f2615dc3864e2d837e100a715c7c90f9601da714c2a90801))) (q (q (ReplayFast.packedGroup 6 0x28544ec8265205a2bec20683b70676178c42b8c6506b23ffc30d81ff1f72128477050319b8640be0628358a05b10341db833b14de17b450a89d9160e31941ac81ff018a3ee46e1862515ba3bb406d88fd16c640ae27390209ddb07540c086d484cb0edc2068f3d1622294450a89d90676338c0eb8f2b18ca0d6463686d9091627fc06280c70ad6112c22682651dda3ea41da85e9205336fc59f4fb3818a183a5c1c1fd17053ce6178826a9ddb19742f68a5113b23ce42b7856b0c1e3d147764dc38d0e182a1f2c3e51dc629f46e18b051f660ebc20c887b0f3a284c5d58afd03fa3be27d9cee307ca370c45d41f183e23eca6e1ca7d07c222d420683af1b85409e2bb8658a04b1c3c389876109b5408e26b860ca043179430d501f813a3aaa80ec13f0282063c0ed501b8bc6215a80cc5d90c353c0e3c988850ca10ed61da8c6d1e062da277bc40d1ded405e2d185d49ffb3ff432843e587ca21d445c501589ae404e3ae90118f8a1c32807c90101b5403616c8794a01719cc69050098e2627ec3cc50078cea035c66350058b8a1b4a801c92305353ffe3328ffea0032c5436f8b0c9fe7113c7be43e587ca3b8c7428eb50d3a2c143438ff29fe3051419d8ff08b87170c3d188309fff051c3204ffd837e19627fdc6d90ad61b527fcc5350f253db60c480bf01e53cce3438c630c0e182c32a8651018a062405f8167094e15dc1ac808f0102102c2ad8b511115105e19d84169e6308fc75943e59dc62c145818e8515c229f451c89c113fa0cec7fc8aef0d6e1ae47988afd1fce3cac1f286670c6a2da47f18b3f1eda224a1f2c5db14fa0edc51c89c113fa0cec7b088570bee3ccc2568aff0f9a1c4c0fe89fb1b421e643ca85350fde19141f288929ff329f41db8ae1147227f43188fe7089e224c5f3840d17cb0cec1ac83f107de033c0d58be49fef1f344454417882e386a7fac57316d13fce19d8655028a3fc62278cea9fdf07fc1ad4fed8f9a1c4a636c33b082e31b27f5c28d0f293fa604e80990db53f9e1db8f509fcb106c43d82c507dd3f8e2318461167d3f862de84eb0a1d3f7e3de89f29deb0d0477a4fdd8ada2daa7edc3ef07e60d240a74fd98aea174a7ebc4131fab075c2454fd39446004c00b80151325382e3398e0a9fa3064c0a14fcf8cc634827e6c1a70162053a7d1cd2108320cec1ac80c51e062bb479e8b111c4629444ec865d0cee183c47484d712020fc456e8fa30156069c0cf80db008e049a285c5bd09d6142a7e5c1b10d4e2cfa7e4c6dd0e721bfa7e3c4191a42388c43d865d0cee10645768f3d16220cec5288a1513b23684781835903fe23a447680c5120224cc30784ad09ae2b743ac8fc701b63ea4023850d0942127c42b4fc7815602bc1fa885705ee3eca7e2c90f029d3f0e33f88d512ed3f0600a89809f7f00544ef4c23984626b27decedf01b53c2633b8f089f77188430d80b502193ee605485e70c393ede00280da9f6b16f436c4fb38efe0a6a7d8c85b154d3ebe26b87149f5b182c5744fab89ae181a7d4cda11e063e9e0ff8b5c9f4b179c058861c9f470cec781835911aa02ac7d0c913029d3e7e0d186d49f3b243462f4f9b86763d441ac80cf029d2f7e35d8bde9f33167430d4f978d7630327adc6ad1eb53e464788f91167d3e563fc8a9a9f2723c459f8f2d1f0e17e42fb84bf096e317c06688c49f23317c25988c49f1f1b8c37088c49f1b1aa466e4f8b90062bfa7c4cf2d18b63e1e2ee85df11893e1636885109f0723c459f88f51192317c79684b29f0307e41594f7f81ae033c62f88e916c6237411c804b04d13df62068e3c9ef7112455b4f799222244c46488d50ce212ca7bbc097013609b27bac1450ca91d4625e87511ee717dc4288ba49ee30bcc17e82669edf126c42b4f6d85f20fda7b5c5f90bfa3c8425f8c5e9ed3102c7b3c14507e13d964788b3f18be3cb425f85fc9ec723c447a8b3f18be3cb42598f6111913b2619d820d0e9e3ca47644f618bbe033c2fc44b38bba12cc2fb4f5f8bee3d7625687129eb72fcc3694f59819e17ea498c14f12620a6a7abc2a70f293d562068f53839e122a7a8c33b082e3d3e06b83589e9b005c00980409e971e142b3878c9e93243c496829b07ea02ac0a74f478fa21c4a7a2c0470a213d0e3d985c510613d0636f87a90f093cfe47f80da9e7b08346d04f3b841a1c0a79cc06512f21a0a5f2c2f917c93cde2d58d809e6b1ba45a04f338d721adc78a86ed118a2cfc230880b11253cc61db85db147227044fe833b041a215c795835b0dc21b8c06b80cf16c6317c3338ec49e5f1d6c3fc8b009e5b19d43388b689e570edc781c33b1e053ca61ad8f2790a217cc37f4f258ff22d2a791c1ff04123242790c5dd0bbe2d8a78fc6711e113c762f588c89e371f0403289849e3308346804f178a021b4a680c6ff1a020d6a78ac6eb1e2717a442b4f11847a08e45a04f0f91e22552786c1fd18c93c2e3308f098b821b4a783cc4b0ba53c1619284889e071054780c20906ad3bfe19289fe9dfb2c4c2e38ad49df7130c06c890512bd3be63ad870e9def0c941d784889deb117c1bf4ef38dca215a778c8fd01b53bbe3e6870c9ddb135c56e4eeb8e1e1c443ce87d709ae2c7c56e8ee98eaa3b9e1928c8e9dcb1e945b44ee3889e2f82770c0db119a240a766c20b081e0c7c1498ecc8297) (ReplayFast.packedGroup 6 0x381e11f8e06a2bb00c401787310e21456e4aa88d90096035426051598f763cec8abc56f10f14556055814ca2a710a48235151806200bc3af8714a29f00c4016914d8d0e183a8a5c641088e0514201494991aa252288dc5db223545263dd867b10f116662cc9147892e14fa7cfc6ab1f3d4516085861ca28719cc68c4c458e6200c40178747188945063618650a27f00c401787310e6a31127aac44d1ea938762318e1ca27b123c0bd8488a2770c7470f8836a27315a42b58cd6a26f44d4245817d02f2331a89ac18302fe331a899c2071f0d44c618e8e1f10651ffe35d87fea25f104c43d512d883221ea895c5c70db5439e018802f21cd44a61079127883e0d5a892c2af0f29448e008800f001a19743398c6313cd448622a837ca23f445c43c511d9e42446e42b91198dea17ea88bc8570de217da88ac74f041a1bf2889c1c5037e1012888c0f9039204e2887cf21221b2464108510b8dc21b8c5b1510980de00ac017828705160c0c1995107864a099a882c23f04cd440e19291018ff220ca87fc8510bf543f63718b5ca1f7108c1ac4a0b864a282a87cc4ef1a1d43de0a1813f036a076a87ac7c70f25405e29790170a6543ce39581011e2143c63d8801ea1df3d84107820721db035c875c4bf096e2d72874cc511325439e3ce87b10e26271a872c5d919b5438e2d58658a1c31aa473a50df8f7a10944414d4b841e352a86ec7d10f9e01da86dc23f0dce0e0408488c8a1b30f5486bc0ef06d54356205836ea1a713bc46550d18ece14ca867c4f309ea2d02866c439087601da865c4a509f93a863538ea0a18f139427790c6a193100c20482d90889431e2978adca18b100c16c840885eb0bd40f58298a187100c20383091c494306113870ea17f0c943aa8836a17b109c0e88490a1770dfc851845311e1416e43d8879084e10942b5905aa173214c1ab50b788da100285ac563098142ce11387d10f9e0da41b6819500ed42c651d8015002627825adc20716b542be21490ad8f7a21ea855c6e3067a215a280c6dd0e661fe42808724a15300ec85545018ff222442cd85010076224c85481b10e661b743d89067106223c44b586fb0b3615a435485c8a1572da485345018ff21ccc36e87b11062140437d50a985f62fea853c59b214b06c459f50a386fe0bec1c050a18bca139c30f509f818e0cfc1ac509d8eca426e027852e96cf1b945b350998e0e1c242c45097802a005c01f50958d6e3032849c77f07e93cf61db8f3ca1231794462508f805a00c4308508d895a181a845c09d012e144451650898bb61902843c0bd01e5421684083eea1070ec406d508183ca0b0414d507f8e8e29fa83ec1e9042534960fe8d24a0f7033c464507985f22cfa83bc3ef0ef6224a83ac31d091141ce1d88c4ea0e3144c25284dca0df1d2c1068d4ca0db13bc566506b895a41a606285faa0cf027404d8836a0cb20044494bcd8fc22f32831cf77041a28f2830c7cd005e00c4389505f807600dc30f505d91b2012a82dc5c920b301944b94b6596ca317a82bc4bf0f663cea82ac79f0df5414e25c86670bed4146277904f8e4a214430d504d8cf2107443e504b9af63c2462f50498836411e3dc887aa08b12b466b504389622312820c7af10f540fe32e8cb8a07b216c545503b8776075c24740cb81962a5481ccee3154140de3da8832a06b1ba411c87269f47129c764c57709b9390e32a8f6d0c1d0ed62278fd481970f9454480cb075e2a241da8e4316210ed658383b520162bb21dacfa315123b245918a51142a276458390350c4e29bc35586a7076a19dc69043b5876a2cfc2258f7ca06b106419d903506b13e8e5448ec916462eac0fe841906760d647d18add14a228544ec8b07206a189c53780d1018e348433b902b1f5140d60628d211f8f19743054fa38ec22fba764cd21160e0edc80586631f8e3e8a065c3e5164a3b24065503389de1422816c7b30f6a3f9e46e88e89d932a2420688b5163e0c947648a889f37075c06d4ec9941616e642d8ab681970f945448a51142a27645838b23076e032c57685b91d922c427afc6d31e57069436d45b987ca2c945838a891646032c5768f2b076e16e445e840d18ca3e6c57681fd0fae17647af4f9b94a228544ec86cd1e5a122c7bcc44b1f953d262e2857110613b8637688568b730f945838a8916462bb45288a1513b222f43eb8ee10cba1b5436981cf06760edc2068359019e3f9c7958c6503fe3de40fe85b89dc32bb44ec833b076e10341ac80cf1fce29447958a1518ca07fc7bc81fd0fae0f844458dbb1e922c6477086d50da6073c2dccf5f18ca07fc2068fe71e560edc19d85db1e463e6c2dc83f108963d8a7a4c7130e1e20f43ae8b3d09b53cce2ed85f69dd71bac42b4ee18ce217c4474885704cb1bac46440cb87ca2a2459183b7164a22f42068f3d162209947708a6f0d3a103419d83b706b2031463281ff03fa3cac3eb85ed14a6294450a89d9160e276c1f08eb50c621a1c79986510caa183c44586250a6a15dc0a2818b095a2b7403b82d91dd62c641f88f490896032c7e588c509ce179437584a29dd7294c4ed8b6d107a3baa7a4c1450d560f841f8844b1f9623fc7a480db0eee029c6c0808f02cd3b86206833b15122c8c1db8359018a0f8408e869d1d6a1a1c799860f09ae18ba132c3e5160e2a245918b250bda)) (q (ReplayFast.packedGroup 6 0x466c24482cb233b122c3a6919ca32745bc84789af0022003c006918d13be466c24482cb0e9a122c06889ab005a00bc8d091a3097615b43dd851113ae097c8c989a706da26cc1e883411322047c1bf51a38022003c006918d13be466c8d0874d22de423c245919d091146864d78011001e00348b7908f01a226ac759897b10fa467e8c989d6a33b467c177919d039e270a8cfc1d513854676016802f01a226ac1b688df231a26744cc802118be2da44788915126e0c9c12d825f07ba04747f081d8a33703444d5802d005e43528ccc1d719c6439e36d85910b95237e008800f001a237c87389d691bf45bc008800f001a26bc06889ab232626cc1a0908f06fe00b4017836d06de102c2448325134e0f4446f50ff897a43fc62c519789de172a847c00d0022003c4d7844912f603444d5919313ae00b4017908ea32b20bc248518d928603444d5802d005e21cc1b6508f86de45a468f494392860034007801101a226ac4d7834112f6464c4eb918d0cba423c4dd86731385464e016802f232310cc1b7518f9322040c1c1518d81a226ac016802f21aa21f28bac4b70bed250e06889ab135e00b4008800f001a00bc4a1844912f60dbc205843313ae45a443e50e7a1ce03444d5802d005e45c66ec836e9287250c8b7c0d113560e643634fdd8cd221f24a1c9af06fe03e406889ab005a00ac008800f001a00bc1b7840b0916072409d88df82062642285c5db0cd217e2068c9c301a2276c61b89ae84c30c940a8c5c7106d034642c800d0022003c46f897b138603444d1834d00de01b4016802b04c245bc223815113ce423c32e850b027607240ed81b30daa3f74201450b84c20034008800f02a2279c847834d00de01b48b888890889054646f826122de45d40a885d9001a004400788df12f6270c4ef89af073609848b7844722ea45dc06889a3067226744cc806d005a00ac01080f902120dec09d89430392076c0d98dbf0daa100c59f840b0a163cb28b7c9af01a2268c19c839b00da00b4015837f01f245bc09d5175935e03444d18339073600b401584511bf6428c24780f922e93c0620f8f0084c326bc1cd833904c244fe2288dcd848e0df2130c9af07360ce44e1826113763d3c8bb8dcd06fe0df40848b59048a44fa8b3c46f080144fe2ec899d133200847b186a7219e186a5acc41f16b20d5a6e6c261135e0e6c19c89c30022003c00689df137617648bb88df133a2664010815102120dec4a1861b219e17643748856928726744cc86191f96250c66b899900423734374849b1189373689f872a82a326bc1cd833913863d3c2ec9177133a2664010838119ba187c34f8fcb0d4e243c0a884c51286335c24a8b429287267401086cd1e5a107c285c8c706ad131606780ba84c326bc4e18011001e00344ef839b22ee03444d183390c4a26dc1308451231a13142f381091a8913162f6899d1332373446d8fcb167e01242de84eb22ce3f8428586d30c3646443a6856f0bca240c4a184c49b9b17b44ce899911fe46448b38dcd231d46460ea847f01b60d628c7c8ff0bda2674008800f004200348c780db06b2108c20f89d716d2453c2e089710d3e1b628c7c05f08420d64248818122560c9a8c6c9af04c211444e1917701a2268c1a6899d133200b4015825b07b246347e58b3f09d6459c8888620a31b0d3412d83d9001a004400788df12f6098422385ed135e270c1cd80d113460ce4037806d005a00ac47f918f01f2463409c842103b606cc1ac84031dda3f767ee8444a31f26bc1cd8339047e0e028c6c9af07360034008800f11be25ec06889a3067201b4016802b01f2042409c80db03b606cc1ac840b080509864d789c3073603444d18339069a01b4016802b06fe03e4273826104b60f6409c916f8392076c0db81b322dd139e21081d5091509864d783390736270c1bf810906fa17b48bb899d133200440078021001a0984211841f13ae453c4b885e30d3e3c2c30d8b6911d213ac2738b3f04822322130c9af06720e6c4e1837f02120df48bb80d1133a26641ac82610911237e4d789c301a2268c19c839b133a2664008800f001a1124206918d13ce463c31289b7091607540e78da106b23acc1bf848901520974130c2611bf6036c47e890311e2237c0248fe0a31f0d34037806d07c210f420689af089203444d1839b005a00ac24581c922e204ea8c6c9af073610346d084491d66078c8bb83391e9e270c2ec899d1332008424482c71bf63d8c3538baea2df26bc1cd8011001e00342458c69081645ba8c5c67318a146261578408a30f3f9c0245185923a084a8c1cbc9003d46061838794a2ff0c4423d517d855e11bc204517b8cd231428bcc423091145de19c839b08a6042c1bf4fa784123e9a7a7c4211e9d098618a8235005600bc3988261050a269a8bac1c9027531a61cd844918d145ce3f98892a2e326bc19c839b0022003c00680f9023606ec1bf81c1089245be201897aa2db06d408d516388aa2de2068c0d11385318e62889d681a30034007801101a2275c6318ce322c6279c7eed14f0d3e25c2631c65d18c6458c4dd40d1935e075c19c839b084603441ab8e3d118e1144229916903ae26744cc802119c6220c36d85911fb945ae2118c4ea2d3448c4e151678d4e3ed28b2c5e30d3e336a8b1c9af22c3040c0eb839b01aa048a8afc7b11105) (ReplayFast.packedGroup 6 0x317a4d5c44f0d8d269e280801e933f094c18791808ea3178c4d346c79006224a1b3c4b10dc21bfa096c99900420cfc19e8b6280db0044007800d133e277c3a8806d003e44244c084bb138e0344018802b0022003c006885d13b61fe460084ef217e13944ca806f8b6e14b2036c06f00da0d9c363843d02590d9e4d5812d938604b44dd8011001e003406885d910ba276c017802d06ce264c3a880310056462c354911113ae186c629865d09ca265444588450a5926ae3a88011001e003409689bb01a201bc0368031005600bc42e86c713b611142ec89ab0fde200c4cb87c70f2a0fe415789c30d523e3430d8c5301f213944ca83970a5a094c426828a935732b44e149a78d6618724d1c1d7024517365f985cc8ea300b401789ab13a61cc425d89c7025a26ec4cc80211346273c3a889a70ed626dc25e86dd0df62e941678207188a033c06a80d722b615b42b984b30a222d8c46c8048a2b726744cc802116d2317c46d8f7f96c601242f04c45933a266401085fb0bfa215479085731e9e317a3a8c7310976271c4ce8999004208343a88cff1f9212fc25b89b3067e0cf45b188c916ca0d7c20f842111d12d9625d89c7096e12fc106899d1332008406a915b1efe0b2c13649b38976271c106899d133200841ad8f0101aa3dfa3a8c4bb138e08344ce8999004212f45d287511e76214442986e30dc215cc2fd8f4f1e022d924d1c99f0976209c3b8882713a6267c09689bb097603443b789a322de03e442e89db1f1a270a4d1c8270976271c068806f005a00ac0178447188a0a0411a838f17f6276c23689b306761034627848b134607246f85193863a407a888c02d00561aa462e8f8d0daa44444d1412d933e04b28b4c45916d504b6008800d001e277c09689910d8e264c018802d138645a44eb914f12e21a7c8c7c6f719c545a68b48c50a11f178c34f861c825b01b4016802b21ee12ec4e386dd0e6a003c00680110d8e264c4e9899d133200b401580210c4a270c4db84ef1b6a1c9411a82fd025a04e407c90a11b8e187c34f86ab0d4e179c4b888f5229e23244eb8423128504b6068806d025a076c0db839693a7423c4e9518d8ce6335a8b7c4bb138e03441cb823510ba2fec4ed515d8bb2215a8a8c5d90c3d423e1cc802d005e0ecc4d5c36d1355418637386e911913b763288e0f8b661e4a683c1a3034a2252622c3050665306e3ce8b46897712ec4e9c99f13a526be3f88cd8933f216c06844bb806200bc7078011001e003425d898122ba306c00f8325133e20cc3f8899720c226ba4cfc011001e003425d89811836007c192915d005a00bc205836f1326108c4eb9061133d306e008800f001a00c4016802f0e261e743eb89d710f62d1c205836f1355272e19f8856933f272c3f888328977003c0068011133e264c1d984ba933f0344016802f0c770f141b644bb80220034007802d005e12ec205836f1326108c20f8421081a275c83089cb0dca267c00f8c450fe218ec393499f8fae454231dc011001a003c4e586e512f603444ce899900da00843928c1b133e00240f681eb0f0a3d2c3c688570f3a317c2ca915112c223c400f853f033a18c431d816919ee2fe44ed499f84b603441b9899f124a092260dc0d100de003c17582fb056a224c85b89da933f2674010892d16d20bd47a544bb806200bc70784ba91bf0bec46f494383da078c1ab48d391a6092246fc2ef091112ee008800d001e096c0688373133a00ac010802f0976007c622887b13ae41844e587f10dca20c441987830f0a1c9c18a831d064607ac11a824905022ef42b083cb078a24bc4748991132631b417a44bb8022003c00691510fae26ba068c99f005a0044007800d005e03444d588df139e12ec4e3836f0816250c4d391510f3a306c4d7c87b13ad250e06889ab005a00bc25d89c706de102c84789af22de26744cc802122ba1224245831f063208fc1be885307061cac39381a12342467c2ce817d0ae62daa25dc011001e003446f89cf211e26bc8b780d1135600ac017919b09120c5425d899512861dac8c9828b046a0f448c74943a2de423c008800f001a466c24584bb132a122468382cb133a2664010898112860c644dd91a31386073c76e88f511d21a9c2b685730da53b76008800f001a46344ef89af22de423c8cd848b1a0e122416584bb132a469c4c08319128626ec8d18edd0bb21d3c068899900422374480804b01b217ec37c84b704d208dc4644edd8bb2423c4d7916f133a266401081030396336c1c1861f0b3608dc4788edd1f21469e84789af22de0d14084837ea34745bc8479136a33b0d142ef88569a0f0044006800f097626548b7908f135e466c244831511be273c8cf8235232608fc4c04943a31a250c06889ab005a00bc3128d06a32700ac017876b050912ee008800f001a46344ef874d2326468c8ce84bb234b1b7437d51a38022003c006918d13be466c8c9874d22de423c24482c7174546768b7908f0022003c006918d13be466c2449193233a467e4d78011001e00348b7908f01a226ac759897b10f6467a8c9c011001e00348c689df0e9a45bc84789af2336122c24480d1133a266401082cb232605f42b988e918be24748d1838306fa068442983450686232425886ff0422098c18c85110a1a163c47851a3a32615cc8b7908f0022003c006918d13be)))) (q (q (q (ReplayFast.packedGroup 6 0x2daa8e4ca27002a004c00b89e2a38f21f48e2c6cd0915470e4498be71a0e0bcc59f51c18052009c3814a199342286447651bfa33a0d0c46451bd80ca26143df51bb8de642e28dcc0e901e205a2871d0e30ca925362a0894d122546de50d8015002e004c4c851b586720e6c1be51b38b8a19c44e951b183aa19d436a51af832a03ca8d6c7f1153146ae5388a8b13ee2a328d4c51f1891469e37783a9077e075c65c848a9dab0c8c5b547eb895a075c08e85ed10c22774052809f012a020c040899b010a183c30380c50c5e048c09484ff020203f43f58a370bc61a7c30d8dbf19c64084272856f0cca1304296895f0e62238c4d9804c8fd7075c256860f018a048c07e8861023a181c31784ff0fd617b44ee8081133602148d386c914a6195432886a9017e155c671902112ce15bc26081e11da9469e25681d7234d408624a9020a34f183c06281230206367a8d1c4ad0bda3ecc24a81d713ba266c09181290c3203f42818ce30ade13044aa895f16c6238c100804ca3431e74415919f9116102c24850cd8732096c27f8f8914360f2c8cd8a26801b00348665097801a425a5e6c00d1799437600690dca16700348594f4d801a3d3274bc00d1d2d3a460068e909d5b00347564089801a0222734c00d1cd13a3e0068e8e99df00346774087801a021a01fc00d007d022e006808a808700340214dc1801a37023f3c00d0fcd37460068dd09c5700347154db3801a36ca5f8c00d17e12dc60068b70971f00345c74b9f801a2e7a5b9c00d16e501de006807696db00345b64b51801a2d425b7c00d16dd466e19c918f8bb23b0a8c0c33910ad3e264ee8095133603540eb802d006204a47c488db009945be0cc818d080943be8778cc6a29f161426e51238d66224288dc6df10ad444631280f2a213189409d50a58aee1562792c2df0665376e1df8fd49b53062c0b34c5585ae0aca622c18d02d12d961d08d0a8caf164485240418082003432b89df12ce2d4421d8c55001a1f344c587c7003e195c4ef874712ce2d440b7879d0066258c4a989e110ba278c62288311066372c7a185bf063a0c8c62f88ed16ca247c4f690ba80831f1c00f89bf0ff2010262ac399077e0dac0758990808301044df4c45801a195c4ef87c7003e1f344c5896716a21e741d3843b0e8e05bc019896312a627845d187fb03fa0dbc06280eb01e226444f381d7118e1ff409180ff1ec92d963a3816f0066254c41888330646042c80f4657915e195a4b8c36b06de0f4c1164657801a216c4f1896716a210ec3e3801f010e02244df847b08aa195c1b5818917b63c944bd4657803e0f541e9899113020c9481d89e0808300344b38d4f12f610cc5b287cd0faa2d44020889917ba1a744b8815d080e1e3c5b88656808300342198041007e111c22a8bdb13c606241cb836f078a08b25b2c00d0112389462a4b5b8d7a116444c49d38d521b4a4e3c4231105270e25f84b716b526ee5d984f30a86128a4d9c6dd09760f3c4ce89b2936f187c2cd861c879f2e8c4f983ce93673c4459f826705962da24cec23d1ee21c9a4ccc1010c3a069409144bb84160f3e1008b5c825b17642fd820d005a12dc1ad835f10a60cfc89a86fd11920b4447440d1867201b642e89e2805b081c19e835a8057040c09140218d663a12008c42510f5003e18f89fe801b01b44e984bb138e0344008800f001a00ac12d83cb078a26444c9802d13760354018812d06b60034008800f01a201b401583c513260f344ef83cb132200b44dd84bb138e274c12d80d5006204b47a7916b0e6a1b744ce89990042081c7b583cf188a1bea1e7c4bb138e267401084bf097a2da446a88db12ee013409481d722361a02096c0d50976271c4ce802110aa17ec25f84bd096e04b446c8c5f009a07440944031883e083c1af402f89de33f2016c00d0022003c016916f12e100b64e18011001e0034068806d00560f144c9914f13ae448c628402b8022003c00689810976271c018802b138600b42f685d9005e26cc4c8862d03ae2d944ca83cf0c36376c36c43cf8022003400784bb138e2604016802f13be26cc4c88b65132a17b431689c3006200ac34f911109ca14ac29788470ee100be0168011001e00344c0806d13a603441e483cf132644244c8402d93860044007800d006200b44f3802f0c1e36a432e8623136e13bc8c089d7229e33f44b851818022003400780d100da0f24874402f801a004400789e71386260403689d30976271c068899d004246044b8914f13ae00bc08e83c71326083467f84230f761ef41af83571c460cfc7de402f8022003c006898100da274c0688373133a2664016802f13220f7c0eb91230db60dbc6718bd10b22102c35486ab13fe122c18c894f929e119a8c0c011001e00348b7c9c3006200b42f1869f18a626546d48625231e26424e7c1010d6a33724d9c4bb138e0044007800d13021ce436e806d13a603441e783c713be264c88a820d139e3f245d289b2a2b70c7c1058266a223176425d89c70022003c00689810e721b745d9899d1332008430f8db50e4a040407e823d1e222cfc25b84a3127e1bec2b387790a85442606a89ce96cb1ce427784bd1ad126ce2b884b716ca04b44d949cf8976271c1068cff1f920d7c1ad82d10842273a2f0c0470bc1276e213866f10f9273e25d89c7133a00842b884b7025a) (ReplayFast.packedGroup 6 0x250c0eb919511be38f40d890ce989b28ec3998c4d0fde3d0c36e8725250628cc37783a9012a266c64a879d0f6a222c20581d7232a237c8d38491215220bc33a86da992b1ccc36e872509ca28cc430811d014a027c62c86fb1f1228ba626ca3310c21ccc36e811d014a027c8fd8c95144631346b886fb1f1312b46d9c62d0a5535c643086ef0752209c08e8a3b014a027c04180690f3a1e7c4458a4308661e543c98a2b056611048d3801903ee14b42248db30ee20f145134c4d9476218437783a90e66209c36e80a3013e020c0348a2f0ede313462c8ba50b8e12f4521879d03fa3d143ca888b143e10cc7c08284992b28cc51d86dd13ba02544cd80d5005a3e245178c59097a35c43d987b519293e2651d8a3323f613fc94d8cff1f114a6e27f8a33147621843778827014a027c3ce879f14861e4c220852d0ee2096c7c451fb94661bbc1d485d909ca28ec0418081010a13f430d84a923f5384670885f6a5330ce41c0406780ce195294bc6e303c61bf263dcc7b04914a563cf88329a9b1d1c6a650ad901e224c17d92828837106c856529383fa1bf2938c01b01e5465e4b3885b1476292c4468d890fde200c52187f9148e49c4407880d12ce0dcc4ee80950d5201ac94992950db2465c08e862f09fe172c4b5928b11e1465e51d86a91496259c1b98d89101a203c3fc8a47111a1fbc4018a4324e201ac94992950db24a2c4ee809511ea235c4848973232e3eea94ac7351476277404a899b03aa075c0e788f511e2242462f8fbb0e4613bc517876b143e0ef48ad52939476277404a8ffb03ae073c50d88f512123eec2778a2f0c4a28cc2ec8ec6a5230b2c1688490a51f15cc2b686daa51b0b241934fb58d5a3ed2945c6af2513116444a528796d24a1646d804aa5071b7439352818f4e1b7c64c927f8dfa102c0fe8368a4fb07d4116527b8f6a317a93cc6dd0e7233ca93bc8690c0d49d6051809f051607d41444967944e30dc51d40678102019c4b380190562059a4b3c08300d2259c0b282b2a4e71a8c6195271814a028c42787c7117149be12c8280a4db05f4245526b818a0d640778a22a4d3108c933c33906b149966218326a4c7178c3598c52a4c313bc6ea525f912a49760d6861ca4b7109c92cc67d10f9495e212887b0596124292ac0a1013e019c0a18141017a03da929c3a7070549464ee809513363b5618e8ed4a49f1ee41918832983b028404f8c1d198e187c06280f902754936386871304f21dd26b3c4471acd492e42d847aa493219c1b55163874a0ce48b1497d90a613cc8df46bf91ae25f435f5047884a411a923c1010d7a1872922c85d14a53e662cf8f98a487115c920c80f112548fe3348f32a44f155c913523d83da215a91dc5910b3e20c291cc369246f07f45d152358dba3162919c5570ca148c61928490a45f14d4328522d984e28ba915c44f179148a606a8a1aa44f07844b34c9d886632728cad1950db1303e1dc8c4f01aa303a912c2cb0911488e3ce882b1116102c24452218d0e1e0290fc1cb091548760b28406a4371e9c37e52198f7621e290bc66d10f1485611c88c89c4f10ac713835ea0b341642e5521392da172a908c7b10df5483e33985f6a3f71a7434f91faa41b19a443c520b88160d7a904c6731a71481e3a48c4ca40b059432c520384b20a12900c81314853fbe19e8feea3ff0d0c11b9120869723341a551f7a26a2da28fac4ad0e1942360a18141017a046a61fc4ad187e21e26b6c3c1008e0492035c0a5013e47d4846806b1a8228bc6b68a330bb2186c27285310eba33dc5234d4193ba02940518095133613bc6298621209e21442f385e50fde1fe4401880d112a1cac5238a43035a1f147888d41109d01ae51f806b0cba0ea451d91f7149d35b66b6875d09ae291c60e91fd8ff2413a8fac0a5013e0214398874123e228ba846c6a9147501ae51d86a9147e28ec446808501021b2439a886100d6286c8fe86dd211a1bfc8fa8a3b0dba2234103820d143e47fc2778a2f1ada1dac45e51ff93ba02544cd861b0c421cac82785e70bca0bf44068be1119206b447a406b947e2234040808514761b248fe860b211a047439a86dd13ba025404180811336021437d86ff0f3a0b3c8ff8a3700d6293c65685011af61eec7cb8be1101e01945b48973167e06b46838dc7164f172c36c406b80d201ac4458655164e10cc7b651ff8dba277404a899b0bc62f743a88d5110ae186c17f810101fa079c86751fd810602040428a330bb2186c60e84ad088217dc32f91fb8ca228da8fcc2ff219d47de35489dd012a266c6bd8879195a3e5c5f087bd0f76203c7cf8b6aa3eb288c8f9c0ef0c1547c629890cb0a6547be27e84a90f2547b62098aa2a3d710cc20051e98f3e1e0a30bc8550c2d3b2659e8ec8a3cf065c624801b01e947961588798a3bb0db41b4819523b9478e1b491e1885e10c403b51df86da0da43878711032a16148eec2e700ed476e46b898ea3b30abc40f8794883b21e443e87b7083a317a8ebc4030812066416c8076a1e7413c30d8621101a21442f285e721e547561e983d500a131363cf8c4ca3a7161c0cc80769e3b17a478e51d1868e215a8e7c6a31aa217dc25f84bd211222547ad86d303520bfc5a94ebd8c8e18fc0d481771d794736489814ca397183c385836e927b1eec49e45bd9e121b4c36a85bd02f6)) (q (ReplayFast.packedGroup 6 0x1fae8cb8a531c0222c45238c07143e0c9452583a71c42083488243a9980e287c52583a704761fac50d80a1013e020c040808507523f4c19c820d06fe34fc1ad43a9a32e294c7008a4b074e38844588a47180e287c19284890816123c51d823b0dde0ea43f58a1b06d6222c06280ef0f3a28cc6c686d1198d301e7008a4b074e08ec6268a2b1a5a08d4603837d236a363c51181fd08660da2603cc4d145608ec7008c07144610cc6048368980f465c5298e0108a61144696823514960e9c11d8e211162291c37783a90fd6286c51d89dd0142027c04a899b06720e0407c8139018a00c41ac840b084211f47558c07111534b66268a2b0476292c37780a3013e020c0408085050207f46c78d2d088e30247e989f11bf22d92604c1fd1c42380437783a91811363e70086ef0752388442983390dfa32745114d718866222a696c09f014608ec14081fd189a28ac7008a4b074e388437783a90fd6286c050837f01f204e4062835b144630262198c08989b380452583a70476388437783a90fd6286c05180a1013e11241a0837d06fe08d407c8281027207f46328a2306ca3026445879d174508ee5258e21232e294c70088b1148e1bbc1d487eb143628ec05180a1013e020c0408085073230245158d2d144e0d04224837d06fe08d407c823b143e0f447e98c65081a31a40fe835903aa0a14062813b1ae243346268a2e9ae3465c5298e0111621fac50d86ef146618943b7423b944e0e6451d89dd012a266c50583250476102c207841118ea222c7558d8e9a5b1fac50d8083010202141e383cb1fa6284c50f4c09a32e294c6cf83e1073238848cb8a531c0222c452386ef07521fac50d8a3b13ba02546048a2307a210cc50f888b064a1e7441c8833191e164c2e28c751a5a23c411f88d9009609aa696d19714a638044588a47064a21d471080951336114411d8489227a456c4a4c949085930266e78c09146531365258a3b232e294c70088b1148e38843f58095133612f42e38511189a40b40244c098672465c5298e01149638841cc8f4f14760dcc1a683d904b622c452387eb012a266c6968d710f661ed45b488db009243346048a2ea19b433451d4dcfa32e294c7008373069a0f6412d83390732292c71088b1148e1bbc1d487eb143628ec4ee809521fa102c5b2926b0c16189451791770b8e44ec87f86f90a1214442758dcf009143f670086ef0752222c3ce90fd21ff380437783a91c421fac50d81331ed6183a87ec6ef1c020ea44458e010dde1e741d48e210c0e3dae25691a49c033804713c827117d38067138a47149e43fc3f58a1b1c021e9c5218f6b1cce1eec3de883d10861bbc51d911d2346197433990fd14663b24900c6250c15468e70087bd0f761e9c5218f6b1cce447441e88430f2a1bbc034887d17a2102c51582b1045a0dba88ec7eb143628ec4ee8095010602044cd8085018a03bc0708a330ce6496c2fc850b18be3c849138a36a1ff1fac50d8e27149e291c70087a714863dac733883d10863884377876b07a228bc76486dd21fa21f420590d714662e9425e81fd0bfa03141b850fd947619743398a331f0b03bc3074e27949e020c04080851fa6291c7b58e0114960ecc2118e27041a287c3b58a2f0df238843dd87bd0fd628ec04a899b10fa388c4768b691276236c8d380491f09389e3dd87bd0fd628ec04a899b1c4e0d5c1af887d11aa0cfc339890301b53e2615887949ed738048cb8a53014a028c3ce87a72402213a700c87b1c42108c7008a229c431cd45254e0194761fac50d8ba303fa21ec43c840b0ce6322c5194d7193ba02544cd80cf1ae2384425f84b713862d9437e841f21f935c60678a3b13ba02544cd86710bea1c0c37d820f040e1b845ae4d2d9e9e28ec4ee8095133600b4018835b1ed619c488e8c5e9937112464d4cbf87a218940778e20989b12f43f589dd1336316479d90ff0dc61b8402480cf1c011fae8cb8a53147631345238d71149e22cc52583bf0fd628ac7c48fd68fd732fc8cb8a5323461b746268a471166292c39a8a3b0dfe0efc69687eaa34707f4626811d232e294c51d89dd012a075c42e8859144e0e940818123118e03148d18a2306da0dbc1ee840b04b6122c24891a705e2114c49a88f123f713d475051a3947635c4527919714a62164525873510ba289c1d28cbf0dba468c4e386fb0cba1faa8d1cc4d148e465c5298d71149e22cc5258a3b077e1eec3de81d7012a266c10684231c46468a8d3c48b09220bc419351a3891612445b482f1126e0c9a8d0cb471fa535c66268a47232e32da65fcc4d148e465c52988b1149e28cc51d8673189a02544cd8ca50f7a1eec92d8b6912da466464ac4bd19ad31366268827232e294c63ec859117d31368cb8a53197e0efc51d919714a61bbc1d487330dba313463e81d71ae21c9464a879d1116102c219848b14563e262248d9e992b1b745d18c950df535c66268a3b0dde0ea439986dd03ae46843f586fa992b468c51d4c7d94761bbc1d48083010202147e98c7d192a075c8d04c95989a1ccc36e86fb14761bbc1d487ea98fb31342f68a3b0e661b744ee809513364a0c3928f43192a33fc5d186fb106220cc94b820f092a171c2df82ef098225544af890716c623c40328249020a31f264aca3b0e661b7439292830dde0ea44ee809513361e74445840b213e) (ReplayFast.packedGroup 6 0x287c1ec896724aa48a2515ca2714a6293c0358067145e01a451f8d63116a291c51581fd0e1e290c50d862924aa0f5c50f83250e7e3182521c069147e289c5298a4f00ce28bc6b18a33148628ea515c069147e294c5278085010602040358fd300ce28bc6b18a3306720e6c5158cf5143528ae0348a3f00ce28bc6b1806b0c5249541eb8a1f116a291c1928085010602040358fd307361cfc8824a2389ae183a4b3c085010602040358fd31476277404a899b0bf617f442a86710cea3c8c1ad406b80d6259c5258e2100d60e640338a2f00d228fc051809f044e1d9414549679446287c640806a87530d04779423b88be3aca035c06b144e28ec0348a3f00ce28bc1d48a4f04761e7452987310eca1d7450f8a47064a08fc13381fd0e2612b426b918d14650ea60358a270752292c51d8069147e020c04080851ab62ed451985d91b1212b466b85fb0cba197c0628a3719121c3c1b78967081610cc6c08a2b0cb211241a08f66991301a451f8a3b044e1c2c50f888b081610cc5158c3b141632226c4c069147e1c343888d1b044e291c50f83250eaa31825dacd5b147601ac5138069147e019c51784d7176a48843078625018a35bc50d4d5b80d6289c0348a3f00ce28bc39887650eba287c5238325047e099c63081fd0e2612b426b8a3319ae1974445840b0866282c5154a5384761e740338a2f00d228fc3868d8909ae28ca521cd9d0fd7040c7c6406b80d601a451f8067145e135c51d885d14a61fac5278d5b1a36259c5238caf1485356e0348a3f00ce28bc386875d1ab51fae0348a3f00ce28bc26b823b0fd61e74398870c80d7216c035885d117101ae0348a3f00ce28bc03587310eca1d7450f8a47064a31846adca47147621745298d5b0d521fe42198897145531863ce896718c220ca035c85b149628cc51d8067145e0294050809f0bb22174529806b0d523e34316861b01f20f1c272852d20d604e26c4c069147e28ec11d86730f3a47d466b4d418d461b5268ec4231a170e6c685406780ce292c7558d1b1166294c05180a500d228fc3ad884f0fde362265bc0c50bf91e063318bd080cf32dc43088b90e82347427787811a82019c39547818e8201a451f8eab0146346c0528d1d109e1d7c50f823f1b3d019e7558d1b0f0228ec0418081010a21443728c5314861a7434f8b3d0f2a019c51b4d6592822cfa68ecd1d1d55350632e8cb71aca293a65bceab196e366c6a04f71847e46d265cccb906ad366e7558a3b1a36029405187311b353aae523873d1d55356e4458d5b11793b9e6288fd29d5728ec2e38781095a40ca639c1cf18e5360e063835a99a31fc441847818f0201a451f870d1a36259c5238a43194b1cf487c478180d228fc398878114961d6c5238d8309de28ec35491fc8f031cc40348a3f1d56291c3c090f914861c4c4b3c069147e1e743e68ca48f033aac43084ff0eea01a451f822712ce28ec39884ef1d56291c2e38069147e218427f8775044e143c6138a430e0e07f46a08a531b3e021404180811fa621845b2833908160d6c3c08423149d1e060348a3f14763fdc32e87810d0e1b6c668812114353aae277873100d228fc413875f1a36287c7558a270756350438981fd047e27744cd872b0e5a214442986e50dd23e647b8881121b62622755c731248a350651d8069147e1aa46a04e21877a287a6bac01901e52e0e5c1860e9a3701a451f879d0fae329611d8a4e983b08ec5278085010602047e98c5d143630745238cd7095a17b44308069147e35d46688ca50f9a346a6bac23b149e01a451f8a1f0eaa0c944198d750f9a31826bac7ef00d228fc38989fb0f2a318260eccd7095a17642f6886100d228fc3eb870d0eba18ac60e4d2d947602544cd8755064a3634647826d22724a1a652ccd7095a021404180811fa6317450d85ed10c201a451f8cd10f9a1f5c5218ca5148d33460348a3f0e1a1c4c3b282790c564952652cca519ae12b42ec85ed10c2029404f873b183a35d4668862a994b01a451f876524590ea651d8859075132061d18c80847708ec6528a329a5322743284967810a020c04083b31fa508ee0348a3f1a5a292c11d80830ec6028c04f8d2914a6259c144927510b60962694cd2d1a51259e1e68966944701a451f87630146027c5114e018d5a3032696c0850106020469691a09b9f14243658c529a5b08ec0348a3f044e34b46c7c0ef1a7f0f441b64d2d80d228fc51d823b044e34b450d8d3f018a21ec205836907320f145138d6f83ae00aa69fc60b06de19746bf4d2d80d228fc11d82271a5a180c8b84d2d80d228fc11d822710c21c443b2862e98df1a7c31f4a23844e31ba11dca1f144608ea626c4552369288e0348a3f0e861d145258d63145d08ee50f8a3b13ba02544cd823b14961fac513823f0756288c395887b10f2214c3748c070cee19e486d88e894471fac51383ab047e288a603c2cd0592099a511c4e500d228fc51d89dd014a027c04a899b0c2e13bc51784d70a56189450d8cdb02061aac1c0838310a60d0c1a291f90e4d1fae51d8069147e217452986a91a8232b451787f91006135c5239013148508ee51d8a1f0476291c45983a99ade294a11dc069147e358c5178ee7147501a68cb8a5310b2465c5298d9f047638043778069180e0ea4223844914561fac511843323d60da4604c1f70459))) (q (q (ReplayFast.packedGroup 6 0x3fd6211917909162d1c62882cb238605f47fa4e29886a38a2977c3c523b94bb61df83a714b14bae1df8a669d1b197c74652e985b20ada973c21b0e214b96192903aa5c708641b450038892400a156c2ad00294b863728ed2a5bf101c0de8168a5bb1004203847102d14b6e44592d9886e4b5e21a807697df1d945f752d58a722daa74acbcd1d294b4e1b48d0306dd48961689224a3ff0e8c8ff52d182d201dc0de8435259f0a9420052cd902a205c00952cb81c648028e9c7350e8629fa033c06723a5475603391d4a3af019c8eb51dd80ce47728f1c06723c5477e03391de801b019c0064bcd80ce2f3286ec06721b942ce03390b29d2f019c74b4e9180ce3a42756c0671d593a3e0338e8e802b019c00a401380ce004a00bc067002d37060338dc08fcf019c3f34dd180ce3742715c0671c552fc60338bf096e3019c5b84b8f80ce2e3a5cfc067173d0146033805080a7019c029407780ce01da5b6c06716d92d460338b5096df019c5b74c45880e10040de8c44a59317742ef8b42a58f1cd41078ba305a20d5a962c6dd0e6a1bea961c7c70f2d4b0603386890d0a01da95fc19121ad4af61e380ef2555486e36f921aa5770b8c11852b98762427a95bc2e506dd3efe03380171f7d361603386c10d86361295ac8c516d20cf451352b380ce089c86087110b0a4772958c455163d4abe8fc885307014ab611f8aaaa0070e9c80151e180ce4782955d0d706da0b8c954c199088541663698eed20b14a9e3398d94a54b019c5a88794a547019c03b8b710a9619427e0c067002e3f02950c18d1b3938b60e28e2ca53f1ce436e929d841a1bfa94dca4b11d14a1e22a8898a4eb019c0098017008149ae11f8aa2a4ab1e643c9830b056540de1919036a4a3019c00a8013002e25ea922c8a90f2548b62249229874e351a913c309056548860cb836aa40f019c26b8fab0e1a1c44720858705ca01da8fec6a919ed47e611f87450e5547d62d484a90ab147a600e85530569473e6a8865f0bb61fe48e74d9d837636728dfc1c52359365e3a68d96a35b06f432a51a582ba101a8d1c2a90f2946861f38640a32f200c54c4c1d8ed630728b8ca9d074e2a2a8b5c4131fb945561088249120e246289dc23f048a084288ec4af149543fe21290fd86461222801c41306822f4489790491d660fc41f7857302ee1e8462f88df03d6400a867c5290a5a4336027862ca16b292c1be837f10ae02a40f78b62a14f191431f81ab22a9425e14682e8a0d7176464350578382030a816c5a11fb140a60878086a027140454d4fdf816e05327c0c1cf203d3d9e17184009e9b317c49182989e47200c5ff4f11900649e2780ce8515193b46277873717fd3b2e546834115153aae2bc855a9d1b1a7c3694e558736329a725cac1041a29d2710ce5514e5382e32d8651031a059a6cfc0710d35367606081669b372a2c52b8a8d1b130e942248fd69ac7358c3d88d8798a22a5a6b1cc511535356e3a48d55897a35526a5c0670026425a696c6dd1b0d346e8d68a9a99eb382c570866915dd2d7e2ee820716bd33263558a3a8aeb16842ba85d49973110432d8651031a160c34d4cb381aa0ec44d14c8983b607740c7804f027d32060ca844498c3019c00a80170026275a62ac52f0a6215f42704c4f83fa2f8a60ec04f05110c3e187808180ce02025fbc7391c952ed64288eca948f096c5234b838772313a1f2c34d07c9294e1cf8d9290471eac6a5482180ce062403b46979042024441146938d2601cc34b4a4f8bc63b42525c853237d291e44680ca8977009c25d49c3804e270a521c74319e528fe01d90ce87cb22341f24a3b80723c42519c3bf22d528be36f91e894570ec48b54a27875e3c0250fc74b20ad27ce39c89f2943716cc74649dd8dca32ca4cdc7391fbd259e36f92068caf027432b41f18076429a052c4972169028e16281f081430c1c7c0409f83ee315204ac0e30185020e0338bf6810300547a6406b8ce621f2034caeb1f1a2c92033c06b00ce28bc0348a3f01021cc43b087650eba292c50f8ebb148e0c946308083144e08fc13381fd0e2612b426b851f1485020e0419244810b08ac389408380d228fc0338a2f01021d843ae888d117902060418a4b10b60202041c08314a6293c51d80a50146346c42788b11991020e430808110ba22f2040ca53149e0214041808100d63f4c0348a3f1476028c050809f144e0e6c19c8a2b1496286c5198f4f12ce04742ec9177170612b42fd8cd7018a19743388bb50e1e1e7468d8a47012a0d544cd86cd0da2337407c813907b20a1411a91b509061cec41c499b947636fc9288490812b0214041808100d63f4c1cd8a3b22ee176419c8f4f13ba028c04f809513360d5c20f8d2d1e5a287c1428235236a114423f9028976b0214041808100d63f4c0348a3f03fa1c2c65c4b83810a020c040806b1fa6289c1cd8a2b149628ec0338a2f143628cc8bb85d906723d3c0348a3f13ba029404f809513361c44386852d03fa1e7468d84e506ae3074523861b083e19c479686a70d9a494459f8451091d286e0428083010201ac7e98a2707360ce45298a4f00ce28bc0348a3f09ae48845c1871092cf01ac51583db1436021404180811fa6289c1cd833900d228fc051809f01aa33d40fe8711051612b44b38a1e94870214041808100d63f4c513839b1466) (ReplayFast.packedGroup 6 0xe6c55953d9895a4ebe34e93aea7530e9c5534e4d88824e9c9ec847908824e9c5a693a9002e004c72684e0a7b736a444553d9811a110432888a527af024436453d5817e4e829aecae9164217649ae4e599cb221ea9e9c50116354f465648a9f14262a1a9e7c51b0afa138a9e4c69d11290e1603980750885020e1c291bf002a020c9e793b127914f3e384830ca79b108c54b53cb843a0ba29e4c083070a46fc00a846f26560fec4458d81278f194425693c58d3a111c9d7c7312705020e1c291bf002a020c38493aea7872c6c56c8ca516294eae56d8b17184e2c72041d3b1011a020c00c93ab0a3e182c9d0932aa7570e146c0801d275613728d6ce5927862c3a329c8a50ca1020e1c2801d235a020c38493ad061a00540b181c50ca636042a782b109b61e543ae8824861b0c3415581faa75b11bc2388014810746b41c28447095a11048f28651038a0054041846f27594f0e58b879f16394f0644583fb0cb14efe1cc8368a75b0aac34e873103f607f444a8b1126a22c629d2cae5154e2b8c5738a790fe649e28d6c385275a1c249d28d81276200540e293b1235a00529dec89511264eee3fc936aa77329545ba8a58a76f2b1c55d8b8314b54ec618883090f294e969d293b1038a4eba9daca8916462a841db93b395122dd455b53b18ca6055c9d7c01501060c240fd53ad803a138422093ab80e64e927ead3610dfe3f5458853a9914a194a9d2d3a5274f07140de8652a74b00640b38658a747023c0488478a74306240b3539f8e621d8c9cec0cb15722b2c3f28ac2a72b4e5454d539b843207ea638cc7115b94e6628f860aa72f0cec60b539595323294547539383f6217412b4385870a0244047889f08f14e4609f8141031e03da9c7c6e50e4d4e365628a9b16023df4534538b8bb22b9a9c4c6e515c94e1e3728a42a70b4ab453e537195ce2a6c5e98a68a6ab176455d4391a6aa2b8a1c2c09126e2438c1ff83850e121d7c1c84385a1c60fec4459371003a111c2568731070a1d9c26e857723ca2d34328869d2707225473e53818dfe4df29bfd361071d4df65848ad30fcb13bc4ee438f8dfe39ec54c820d15010e161c290e307f6222c3f285ab23ca1cc42569371071e39f434e8cca8fcb4dc41c290e307f6222c1c7815d07fe007400c8447095a1cc432885470aaa137403b876b0fca07f410e93611faa4dd29bbd3771d764df43638b16a6fb224c7ea8d03004e39ec5208a051fea2a629bbc6c7162939f673e8b24a693340c4494fd5a6c2224c37f8d0390062c221c7d0e302ba023c00e8b4d0a8e137428f85230ed611b403b81db0c16340c8468f6d043a478a1c2d371003a0e143b3875b09bd0e169b88091011e007400c844726ee1d74384875f09b601cc9be93490d3a22e46b8888b01ee11ec20583f903f60e3c1c292fd112a2c8c5838a6f1d763f529a4d37126ee1d7441e9348a6fb1d74360881926914dde2209376a53b4a745505375a6ea2c929bbc6590ca20fec3609376a6f71bfc58753798dfe2c4294eca89253a2c429bbc88b11714dd65918a8916223a0c88a8aa0a5c70f4c971536995b64da458e537387a60da2791cb1f16262c2c9b38f22a6e3218c9ac536f961e2a1c94f8a9ea6db2c943548b04a6d72c7c3548b00a6d3329458b536789de2b5a9b2cc5315b94d8e12b81faa0ab2c7458b9055161d4d8636e86e516110e460fd839104ad4d7e583918d15d94d76574920f16054d6e3548b02a6b3227c45e53578d522bf29aac67315f94d4e1b4836f07a203d29a8c6df0dfd4d0e58e934316414d3e5718ae515ce31fc574534d87664d2e19c8b74a693007426d85770afa13e42da533fa67e2a729a3cb1d26872c5c63f8b0ea67f2a6c54c8c7f152d491621b8076a16b05740ca84069dcf01cc00b8013031a3b9c6c591d712f53b9e0cc81970cba42d41c4836b1dcd42d62398017002647240cb8199267e063432e807102de01cc019896312a6475c2038447056a4d0c98592450d12279c66b8cc70bb221f443c8c51084a15c44748c5f120242d40038495268b232c06c52458ab23644922534380e206640c68407056a01cc8eb84470cba005c43c8893112a1e743f7869d0f261564446807302ba195423d91d6a6832d0c1be533f87320e841b58992a67b11ec20149a7934e262a99dc5870f254ce603b854f1d1d4cde3ca87c91c5646968f091a4837706ec060811aa66b1cd494153338eba3012998c23d265f201c393530b802a4c2a996c4bd191a2d7e5d28f610bfa2d7c2fb532ba1c6360432c5329a05e183a764ce8f1c563b22993c22306e1461e0ea81d7230d4c9646d804892a325442334f819f02123a991c65d2445052e0a3814aa6430ef4782531f888214b298ec8b115694c6e0df84091c5a0b6415a5319921a053298bc65f18b54c5620c8e0ca627075c2118b49234d03ce3068e4101e54c4612783968257183c0958606a61f155c3c9530d83ae2c1a985c013002e26fa984c91d11d14c1e2ab9254a60b198c67153038822407a980c289050e0b7419952ff95a62b6c64c8ad49ad70f046b552fd80aa18ac09f52fb902e0cb442752f981d60daa97bc4331ae20dac0758bf09a0b1aa4339887d1a0a2f8297ac6690c891f96048808f00ee05a42aa92f3066a1f9417452f39092210c17452f18bb6197c2fc51798caa19440ae854f00ed)) (q (ReplayFast.packedGroup 6 0x22f423780170d8250d29a7ccd7269d519663f8ae4a8bf11bc36080168727020c1c98687278b0c449ac84a7094a22e4423945ea6f74dec37f8d8687274d64253831101064f145b883931fab0aa43cc4393a78a0c440418b710d1a160c271876b0a46147c9e79359094a129c2569417086a517c3988fd508f6006c23581db002e111c398883d07120e4c2da81410d3a03d41b5889527c13f562238309060a3f5417453c5a78a32e27eac1fd1fa9518e66b8aeca8c316d400b53c586224d6425384a5279e517c25681c5278a4ec459e8815002d517e2378471002e1b0440c85b4a8bb1d7c3b584dca8b71aa457f545988f6505e0e29416a8af2a049a58aaea76b2adc5508339276951563639412a8a71bfc4c553598106227ca139358a8a31e643ca85550fde224c985544f953e2ad45298a6c9c671b0440e8e32a89b0aa4a25c8130f294d660418c4718921d749ac5449a7620aa4a18c7950f321554412542987fe196a456caaf0f422ac2239ccd713cd0c4604184732762227c45694290621381e5518a75151a381c52d48ad803a22b450d81c5002d11e632487930b662092188c89f08e60c4438480832892181434392c108ea4ec4a25944d0ebe50c423c544d888e032c4d889ef14522b245638a7515962a341db8ff4a8970e241b654499892511e3ae88bca88b2b1c6908a9ca8870b641b7543f87562dd2456c01b0aae22b29ebcaed1542316c5374473a87e4f5c2395441912a2b745838cf1163d50fe4528472a84b176457553fd81124ff2239c083284a11caa1ec36f06d20f1c07a51a9832e06641b74473810611cc343889f1176227c041847306221d6ca1350258206296a239c3110e12020c2c18c492352409429187650eba11cc45e543b819650e655d93550bed4ebe0fd808888e7160c812943916e21a3442e93af282e111c0ed847301220c241828d8105d2196c205800d028a36748d5813b1b460fc49db54398b06409445f53afa82e4f549d7865aa86f0f1c1b65435914616d2a19c5b3002d50c6047808d285a20947ab540f8196503c5f08abea85b0704a16542f8d0e22faa16c1bd0186021a9dcd42b0dba1bfc9dc8e4b16f23882798cac9156a3cc4543542b97a22b029a1d1ad10f24d0a188c311113e50a642d84748623227c0418311284f1a1c45c4e7398c2005c00a80131ce5509600d84a71159507ea0f8b0d162a39ec590541f90fa2c146ed8a6ca82f023c0de8d810cb50c460418441188e006c188865b114a4f5e0e28479038a4f5a9e9ccd715c5460e9b088ab91564152456c3110cb522ae8d688788ca7335c5754311831a06f40b34083888e020c329941706221c249d8918309a246fc45588ad2842022ca1248ad91564ec45bd91790caa022c15483fb0f2a0ba441f8824915722ac45651838ca60c449d894170106111c9e99183038a5084a1384cb283d509e8c181c50ca64ec49e98083088e50343c985b3002e50928c1d3d30ca60c44a0b8083088e48cc5bd8651137e50343ae9182a7a722aca0b847108da194c18893b10e12020c22384ad24662dec32889e70116278c2a7940d204a1d947df89810bb20e9c5ba85fb01a203147e98d67a3c20dba188d427062246fca0b8d6727a650843298083088e50a4264941ea8533e8c32c83ff0f31509e4528d67a82e194c041923316f645e415494270f2a359c4df54278ca6505c456d1790552228c3ca4311a82e194c041844708824e9c902865106221e4c45685b3002e507a188c311167a0222a0bd1bf0ca64ec4a0b8478a84b004ca0f5417a37e194c04188a5282d508e0d38b6aa82f4ec432a8e3702ce01c49138795114611e29fec013002e505a71bce3700254fa632886551f464f549cc53d3a762194a813cb0d16464f4c5904653a7d2194c44583fb086a10dc81380768ca7020c32993e9088e4ff4268932b282a0594455941fa79226fa9fec08327d24ff4a0a8447283d508600985ab2409507e34e84ad112a50769af8b24a837133c1c491e2a833279c6738994a7fb4ff4256846f282a1b0400b801318c2505e858918d13cd50565bd93ef0ca135a656e8a891ad229baa09cad5150235a4533541190fa19cc5728e0d15cd4c5656593151649503e5658ab706824ed2a06c577094e136aa05cb2517922c72a04c7f91589501e5638b2307ca2a7298acb19163e4c5455053f196022bfc55593df14f94fa69fe93f127d150165638a9d06760fc2a01c0e5018535a62778d68985730ac4d0540196321e8458f53f1914a4fc29ffd35519b6296a9fec08f1b024e9a9fdc33b19d54fe65768acb16322a849fbc33b27eb1b948ae438782760e1c0a153f381962b2a5dccbb913614fc642e86550ca206f49d7cd81012211ca726c13b07bd194e7268083265605949f7865107f6222c22384ad0ca64eba9f7cd81094e022a725ce4b15194fb69ea860aa7d713bc5ff4e4da37e39349f4c47927ae02449f3cd810ca104560608114a7cb200c58b4e4d914a39329e3cac315822b1c63f8ac4a7830f441b54e4d9c9a4cac0de93d50ca215dc253939909b93936726844127824f1a9f0cb1116321b7c94e53d98026007a9e3c08327b24f8422093c6a7c7262c63f801ea7c311049d384ad0e622d3400b801318c239ce4cb898b0f4e39ca9efc23f16cd4f667268441088e11bc32c865107f6222c9ec53dd8766) (ReplayFast.packedGroup 6 0x5394a698ea91d4e2ae46138ac49417147c29184d70eca282aa76c6550cb21b046c04a0b881646ac6d1814503164f540dd81db1415539e44e94e6a9d70fd4a74c3ef0352053aa73cc1711161954328818b0aee01dc16c889b2549539656c8b031aae2c6aa63cc2515a14ede02983db0501282e09d93b707e2522ca5b94c7170629645058a54a9c72afc54a92e115fd527e55f949f1555538641b82cb10610a6e1fa83f105ee0a6a8a0c15700ed305e60b86c327ce450432a857729bf226ca4454dd9522463454a53e78d86023c9f354db8026056ca6cd4a100ed534e5528ab1184e2abaa3ac01f13c2355c4ca4c17982e22fa849cbb71351305e60b9093169e329c3849475299b227432a547590261e5415694cb299a3a5a849c8bf194e305c44e9092a7ff0f6409c509389ae1d7c99581450e1212b439886511b022174048858b04ae4ffc74b81670032029c15d92f30816424c56494751569424e43d887d2116424c42888550bca534c7538ab914ea535627791f8a9a72a945398aa3135a0fc4277872b089a28ea849d4d329aa1b2ca6b909318a62ae2a6bcc531549535655f90931555534ea69909320662ae2849c3411d52424c42b54d3a0662a92a68cc531599533e5b38afea99b52849f654cb80e2056c04482b2a9933b6c51c54c7950a53164fb8ab2a7fb1b049fe89d6982f305c45f53ff9b020244038815b056e07ec9f74c17994e1d74a068d28870f368c9ff83871de6305c2ec948aa9871bfc37d87b529834c2410854b788922ac2a45c449154d4d662fd81810bed4b361928a7e9c670d045594ca7994e22f496693591c663ff42208fa30a3e370c0478d810a9e1b0c44d948aa96b042451f54b395d252cc55953ffa7fe2a8a719d4b7259a4d646538e33296a4fa2a5fc0bd007d38ce9ac8e32a97b075c8ca54bb878a4c42a5cc3dd1be552de96693592836329ca5ac89d117952ce8728a6aa8cb519457154b18f260c2c3cc54af87420ee452c49a78026318400a89a7261552b615194ad01113ac640f8eb0a95b092c0fd54ab955a2a5c1d08358a953004c63080151316007c3d892c4a94f085c0fd54a583b64422a51c08d1049528640f82a30f2952469f6935d82c2021a966cca7117d22ae8d688aaa41f46b4256935d269e4d1c1c886fb1ce22144572920f15fd41561118368915722ac82a86fb072139e62d68d80994f39e46539359292251743b580730aee519c32c8ffd1cfe4b343c9549f868211241f654919cf21dcc28f8ca726b2222c41e949109a6370c0068195087a0b64952540f8196503ca4ec4551545526e5658b251542526620c83f4855b0ab43ca4ca7994e22e2a4bc21d03f60db41c58256a92b0a9c3cc548982ae0584a448076a92708fc99a549188821e4aa47d30b1d0a4942a41d48d18c14ee6328947d0cb138ce270844100e601d432886591cfe006492a4ca7a906160ca2e885d1e6239e42c1907109ba146c7198813188e4b047ab945d0c0a197425687311cce1e5432682a305ae0b641b78da3291a021c06180f9021e329c72d93b9158e1124559548d80263f049288fbf1fa6262c710c4131e79329e6d18eb9194e2b0453a8e4b1f91329e6538e20a907520c28f8e7910261e4c2a784410c162274a45c65527d2208405f94899eae021aa42c3a72909521e9ea836ea90b11245ba54839cf2204c7d18792a903314c56d547987ea0fdc209947388922ad2765cb632095368e6d18ecaa8ab3e8c733544195fe51545f04e79a8824d64a0d94731cf21dac398935928f651e2a3fce85158d51f60df93d4a8f71a74a38547996222a245838acb142a29449b0869d095a032c445800d0876157c2bb84d30cb22bb49bc8e7f2362029c25d85e528ef13cc30d5473a8824d64a0d869d1cf2020c7d184dd0cb201cc44581451cfe36742058dbb017e51cc73a8acb156e51d61a08ea6a8e71dcc1e2863b04e20e5a30bc6170e5551c644a889110065152a37c3a727ba2a2a8b6c1431c7e45b409f546d955a2abc74e8e70a8371944a0d8440a8d7095415c8312a8d3113c56054679f4613742c18650a8bf113c5645455889e2b0aa20ce79117150d61068a9e9cf322c473c53598d0e311a73cce790a3e21743b593589ce71b043618e72a7db004c0b353598e6251043618f3126b250d49f653599e6212b49ac53eda7da4caaa20cf311972506ca1ac65d07253cc65648b21150e2ad41d584491e61506e32893e9011e36029acd3591cf6505e571839119ad4d666d8806b95ca01ac57f4e799f4613742c18d289b374f1473c83871b362b1c560935915714f165878adb16424d662778db49cf30e1c9cb8ac11cf22b0a6cdd12d08923a721c9d42b10fa36546d843879b362a52188c7f910062c4a182c8591175020e43183110106160c9ac84a7094a50cca0b83930e12132c9e28b71086a0c1400b83870bae22f4a2f9434870f4d641889433282e0e4c3848083278a2dc421a83050d1a1344265801b0cba111c25687310ebe22c402a847b03b6506c31580f7070e5154a3153c5a6b20e4c26884cb062250cca0b84a70106160c9e29440860b0c2418282e8a8831974223869b02ba196c34e945f28814d0e32d818d0d350e4e18893592866020c32e84ad0726519c3439342a867129c3cc93b1167a0ffc32d81c52865519e9e7839326b212942538311282e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54125815d241e134c03b82172a99311e256955f054a10042058435242a39649a34395876a505434e8f37240a265c62383b50716505479b9205072a02242568731116239ca1cad4151e6e48149f1438b876a137c25687310e123c2400c8d290ebe1d7402a95612a0e222c21a84371d2e557ca0686591ffa0ff40fd82350d92024412b862b07160e549c88d6910fe504aa83c7091e1234a43af956111715076a83941caac713bc62988510e5555861da889d0ca2557c6c082a501224e4a694cd291179557e32886550aee057403b555d88aa2aba694c3b51e12137c0418d2929da057442e81e10e121bbc25687310aee360403b80910b160af4152954d2726100411a825b0eca102c21a9539242a51bc9ca929906722d9401b837d042606b448c908b08a223c290acb15163638345904f098e120ed426f84ad0e62505434e8f37240a19647fe8993132e0574aae875f0eba26044ca8c470dca258c4a980330d3a22c406889d713c213bc9fe88571d2e35ec2f385e5057a1cac784921511d155761da94151e6e48144cb869d2aba007c66989beaabb0ed4a0a84ad29da1b0c0b2815d13be007c4cb8c27132a135c26a93fd2ab7555c03b5559876a45e4aabc43511154b3e90292cf0f25555659f90918bce4242aa9d3511ce21e9ca1a5551962a2c2454c8a81155e08345b253e3895a4f8aaa6c2a503f5551656e8ab721a629baaa0c271062550d6a1a8a8684cb099447a52b1a5622ac2a29cca715cd4d262118e0c915722ac00f5231962648c45404a178562102226fc3b50106137c50b85830c0a4b046f1d1e11bc6359a6dbcaad08aa4d2250bc863076a137c2568a170a3e180c6db8fa3240a1cc43b9954526c255040fe821928a55506aa08772aa8b47944c586dd0dfe07f4aa0cd3f0c5d4b3e3f78891137d36de38484d91acd285e26f860b01d203c406291f3076a35c404184ad0e6236dc50b92cf00ea15dc32895411316275c73d89972a7e39a2aa0c3b509be1cc425680831ae247cc30580f101d2031450b92cf0aee134c02987731ffa36dcaa08b4d11714b3e8f0807708020a9415495451315285e6db87310e12135c26c875f1d2e478c8f082bd0732100415282a913be2654019895312c6275c4f09415132226044cb869d0dca011c6b6904b1fc24cc450b81289b6f12b46db876f09a6551c8f092cf00ed36de39884d709b2478403b840105520a944ca89d713c2007c4cb85c70fe236da9f1c99727c6277aaa0c219002a0aac125832d08020d8c1404c47996a26fa26fc3b5010612b426f865d0b06311c8f087090802100c1b7816510420a94239553786de04cc1b45401964a2c5c3f28ada9157309c4cb44df876a020ca9b92051ae212b4398940109be55043b3954d23ca4d84455554f8ce62b92aa6c9e713ae46344f0554b9a062242aa4c6ff282f505c587554793be02240458087295155164cb8e7b13ad550e22a8ab2a8030ed46b895410eb60c124d7cb19280226baaa0c3b5010654dc6b88d29117154fe4099338aa7b4794045953b8f2652c44125539a9a62acaa9bc5770882478438484010806359c0b2882105520a949f7553595824a7c53a4e6b812239aaa99d3b90c15269e044808b010e269aa98cb0f163a2a1c55a952f8ff249e2a96cab11dee29caa95c3111a9d54a69dc932b1b02549e04793d4aa4b29c44fb8a8aaa472abc4fb8a80aa4352c476e8d14876b218c1da52bd95962a244fb8ab6994f2c743398b0094170dbc1b483d501e90ed66538a0b076a1a1c624875d117a329c50583b50d0e31243b28709095a4af4a8dcac72a1b2a144fb943990ba2aca95ecb710d0e1974a1c92bd1d7621746d18cd714f22a9ca458b74a57b10e442e836f018a17f47cfca7913ee2a9a1dad50d1416329c384951b0eba1d7c62486050cba0ed4065951715910ed632e836f06da102c1cc887d15922c945828f31257a0ed453645bd9f3e16f2a8fcac92a3b2c947718b04aa37543445b551997a250e2a86ca0b194e5434302865d0e1222fc3af951910ba3cc2a8ccd1f06de545e43e841318a22a32a88c41308462a32a86c5830e1212b434d865d2872194c69091a929b9362e5908d8b158d53e643e88791b621e845e88ac4a88f226c3ca4a0b9416544465394f91116511c398950d09b2003445e875f2739545656187e515715436a2384ad0e62544ca20950d13564d52a86d50d13562ae43548c52aa272b745838dcf95da53ec66b84ef1b9d54466538a0b29f254443af88bcaa23222ca238709095a1cc43ba883d1cce1e542bb8555281a0b640068e970316195484580cb157229d456589b10d3a1b240ce8c5320a240ac27788510bce2034a87ca3b0e5554364d58abea9ef510440194f6aa17113c55c550999ce2ba2a83c89110063d1658b8aff231a2b92035c06b162d15ae2b58f44aa0b03141b753af94a227645658b1f275e2c927bdcf7b1595540e58c86e518e154065648abf0ce62aeaa7fcac31572329456254fda6b62c8aa7dc5d915d953e650588b8a9ef353ca7accad157d53ce56e84ef0e5953c6076860a9dbb155476e4e0f8aaa383aa77c44f29cf1aa455f54e587662a829f3c3c506d14ebe8018ab69d4f1954061869d1a5d305e3ca830f275e2092505cca7182e222c45894e727ce2174a76889d0ca215dc0068da3028a102c25687311416) (ReplayFast.packedGroup 6 0x160c9fe869b0332064c0cb94a7290e192c32e8083095a1cc47308653282e100c13a4e618d3a507400d84ad0e12132c3af862b00aa194ca54951710ba0dc473094ad82760f72a54c6531ace3144a6e541d895a50729fed4a704e21a1ca549487113a13449fe54a984e2192c2c1808323ad4f1643e93c4a94f521c13886491c1e52c400b86c31cce22f2a43c2710c96160c04191d7076951d61528408a8cb2b2455a906b15d54f6e5558673154d4856aa78afe861f0b7c200427190c60c3c25382710ca139fe5638b21162a39dc5864d6b9b52521a263cad5150235ac5334271861e129c00d84c704e219647fe93da870f51c456e94fb18a509c645f92150d820c3c2538ffd002e007445384c70036196473f80710572061c0b78da927721a742498083095a1cc41c3827109921dac9b09549282e009c13a8ac9142229345758a87160a194c10582010ce2366e62f827796c60d248ae42759cf601ae6d8806a84e3206c0a284ad0e621dcc1969361062608d4138827504ee093c1b881bb0272366aa29c8770f4e3aa2a28c44915810e1e25687310e12132c268875f00aa18ac0a2885d06de06ec79883d902820e1ca095215861e131c25388a7242a4ff634e84ad0e6251c473e521589a21c2400d84a70cb23ff46d493b924294f8e5638b2115d22c0c9c1c67317a1485634e947106de4fe2263c30f094e19640ae938327c63ff404192150d82005c458876f0ee2131c03b8435065222846f65215a7060c3c25393fd0cb205749f184c7242a1dba96bc88b099a4b5a90ac827061e129c32c815d27064f8c43a88a71ffa12b439893fd0abe131c26686c90d3a162c90a9512a7fb0c3c253865902ba556c9c153e3899e556a9c1c89d11714ddeaa98aad14ca2a5c0819298a6eb0a84200537195ce514c66b534798662ab2967ccb51d254a7e5698f0999ce2b8a749cad519ce2b926f6c2a12a820ba2598c3a7166135a64488803188f30cc55748a79ffa3b74a5880168b7b4df4588438b900e2daa187c86307160ed4041830f0b7a35a445384ad18f615dc96c8f09188e305caa348a79ad20e2c1878edd1bda229ca9d4ded81060ed4749830e9ad30ed41c58ded1ad251742bb865907fa20f43cb4d699bda020c1da838b061e3c242de84df1ad13c268f2864f142d35a62568c7b0aee4b646b488b89bdb0c3c34e838b076a020c6ef8ded28ba01cc03a8577240a3ff4044808b2a7e4ce467d930a9bdb16f4187838b076a137c04184ad259e35a660b83948b7b0c3c1c583b5010612b439887091dba16f43af87651bda31ec2bb8c7b0c9e285c6b48c4798f6193c50b869d08120aa41578077032a3c2462394209e13007c67b89be9bdb37b47848d69982e51d22dec709061e0e2c1da80831ad216f43ae929f1bdb0ac46f681faa53f3b7494f92cf8d3a3a4c967529f8d3a204c3618c170f260ab44c089950c9e13bc5fc89e323f2214462945bd871635a47fb8edd0e120c3c1da8083095a1dd426b85bd1e1354ec749c64f080535a6187838b076a020c44e8c7b0aee193c50b8c7b0c9e10246b482a90386021c03b8e73832a030a6b4cc7b0c9e102415794211cd131ee32c83fd0f31311e0e180c28b7b1b0c60b85bd27f9305e361816522fa5082187c38b076a020c25686510caa45e4aac85770aaa0aa41878c4728ba1004154816316f60b8c60b816323b252a47df4c47861e137c1c583b522f20aa432a81630ca2155404184ad08022dec17183950b7b3ab47498014872b264c4c5929f13010c3e26f838b076a45e415480830e621c241ca875f0eca100412d86510aaa19540b1917905521e5418787ef057a2dec20594ad294e305c7df8fd30066265442e89e309de2d949308725021223021cac38b076a19442aa865502c645e41548795061e1c24aac82bd16f655344eb83950eba226c60b43958112258c01984df13261e543f786ef0eee1dd44138813137e514422b8c51168e22440d885730f7e25fc7cb88f0871735a44138c47072a07841c59361076a137c04184ad0e6239cc34e8f370cb23ff42de88751e12096c3b5945d0abe222c20583fd107a212490780150b1631ec90ad361112a422c9be86ff0df60b3c4488d6585fe200c50287c108b2359263dcb2329ca31ea907c24b062531ee56e8a1513b2294434e86c918e2162c6e3902b18a62e2446f80b518f53c267398c470716137c398869d095a4f849b088912a96465c37f820d10062a022dece730d3a35a4623839503c20e2c25687311e121dac73e93832802483c9b0908b26fa224437d86ff1cf60bfc3de8877004e281456a85bd15fd483e43d908b26fa1e9c3de8a0513922b5457f8dc72056314c82580b516c53c26623838b09be39cc398936126ea1a742568f089ce735a462383b5072a0e2c9b084df010612b439894672abe1dac1528401086a0b8c9ba8f091ce608d4aa64f09a6c2552c1c794350dfd39ce9b0937526ee223c3934d69988e22f2694c3111121311e1ca838b076a020ca768163188e34a43b58fa3169a005440d82ab04960cb41894d29872a22741da80832abe0a947b39560988f0ed4a76815d02c60e5400c838b09be020c25687310ee21dbc28f8523188e1a743608015055610042058d29086a01dc0ed84d301ee21740dd933f027652cc9b89465181e299c63f8a649a5353b40b18c470d82)) (q (ReplayFast.packedGroup 6 0x20c38994731d7627ec3ae873104560b8c445865d0d0e48741ca8ded0d3a444c3258e8b002e0aec2348447196a515aa39cd7104522dc21cac08311721c4c3ae875f0e6208ac171888b0cba1a1c423883d072a37b64cb899512c6254c4c089e11326279c4ee887f0d8e11647ad8dec872b08ac17189fb28e6529c1ca94b38c9a101a1cac4471d7609d42348394a8af515c54c54a784560b8ca3ac9fb080151ce2a885b509ca1004223889513ba516aa30d1e1080551562ab84ab0f2616c4a9d543ba582183aa13c6550ca205742a58076a45f1974917541f82ca2dec86284030cb64b040cc94138af21a6a9ffd2c12223183c8888606968b2d1404542bb93f60aec11553d380263efa9e7c5d91a89449640b9124a78b155440a8792a687224444a8c0d100629044e48ad5150240ac2778dc72686314a820c42920814dde214887ca6e3181c30780ef0c5d4d0e0d688510bce543a838d0c52581381e17192c08ad715bc2b54ded9ec213a451d4d9f83fe0cf411c81f290d3154404547098aa2005a34bc0751b3d138e8d4943c894b3aec25244e18cb615e48f084df8806101c18482b4898f2a04557823f098d129644991970d8e290450289c91fea2c5a1daca8716422ad49a68a9e872b224c8cb86c728ad0cd6171844485770b8c202427d98a22a8213ac01702c6196a138c5bd162d03de9ab93468107218c1ca80f704e2160c270827d0cba12b404188b126e24d3a041c39501ee1104138858309c209d413e865b0d1a006c32e84ad0106059c04782bb2a764d3a15dc39501ee1104138858309c209d413e865b00361a340418167011a2dc432e8e6709c61dac270801d095a1cc49b082bb2876003497981fd0dfe4f4a041c39501ee1104138858309c209d413e865b16e24f3c8388083086a3f540b183350ee21a5c2da8017065237b219ac39501ee1104138858309c209d413e865b02c62dc421a93cf20e2020c41e934284fb0e5407b8275197104ee2118a9c81ef09f426f88af04e2137c1ca84a5076a132c13a827d0d1a129c32d8d9d0b06529c3b1801b02ce023419a801d0366023c5b887092a760aec174800d01ee4fcc02a886910b604eca958e069c9b1a9c5c4427d9c9a12941da827d26e3226c59e427d9c9a217425283b5099609c432e8275072a137c34684a70cb6367400d8167036622c43ba862b011a2dc400e8709095a0aec444935305d203dc13e813b26e2460e5638ab314d62a742248a529c9b22f41ca827109be12941da84cb0c56160c384801d094e006c34682750cb6059c04681b31b3a020c3af805504a6217c1cb918301ee39328c1c00d28793c8e2278f7a9cfb2b0c5658c791545146e02a93fe8a270034a9b44df894a09c41ca865d095a546432944a584e2020c7918b711c52020c1388f2316e243143269183094a3c8c1ca851b0a2609c45b8843504ea160c32e8083113610042da82a11cf91296791827116e2460c26f839504ea160c041940d09b6175c252865b02c610d444d9343a8c21002791c39504e2160c0418f230d35460e4319182a4234784505518389be22f273ec4cb095a325c73e4f2382ba475a73ec47302c651d40434473802a11ca26fc709072a09d413885830eba503426d84a50cb606340b1807709be10d4423883d28c24bca4c8ca79047e2a9a2decc511531137e1ca875d281a0e54138858304ea4d0a1cac39510b209d4138899109be1a1c34484ad0e6239f41da801b094e132432d8167011e54ec9b093691e4648442de4e7d84e2264426f86870cba020c25687312966460a4c8c39504e2137c34392c104ea160c32e80830e621d8426885d7076a52a486281650c9a058c9b489910542347c20049918d2e13e42da930b002a0c444ca8d0d132d137e1ca82710b061d6c3b486872582181432e8083095a1cc426f899129ee39f24c8c85b1bc639f46db936f1ad21aa46ca8afe89bf0e543ad876728a90e561388687117e509c13889910d0e4b04302868904ea1974256873110ba0e5400d801d094e132432d877309be059c046852305764ddc1118d3f06de102ca0f839326f751cc5645377a6c21dcc19784ad0e6210fc17481fd26f5148e4098b3c89bf020c13a942704e2160c4c89071072a129c26f92c109921dcc197865b0d0e19740b1801710360a846f68313081608d49e244df9032211c2da4395a84e020c42e82710bfe160c4c886872582181434484ad0e620ed426f84dd28ba475c29181650c9a058c0dd8fd503b604ec72d8395054a100420582e32aa207ec11a9376932309c4a1782710d0e134426b8083284e17fc1da87092582181434485830cba12b4398875f10ba475c02a81bb02ca19340b18fd503b604ec72d8991054a07ec20082350816504c43e8adb09de5376372872a932326044f18995132208fc2778103255d52ce96094a9a9523f52a30c2a128c1509ea138270a953193486254a78eb61d9c271548795122c649ef8ab684eb218c13a5463957229dc4fb8aa4a83b2c149fecbd1157d09d613893fd04ea529c32e84ad269e09d413893fd294e521c34e865d095a132c9b88b03163633c456c537199ae2b9c5728c27159939860e78b3e84eb4dc4138827516e24ff4a53864b0cba020c7305371916209d2730c69d095a4314a38946284eb4ff4a5382710cba12b413a865326e234e47a2427584e2) (ReplayFast.packedGroup 6 0x342c4854b0e2631c411083651a1a26fc3078805014e2bb46e78387095e3322930c7d70e0a2dc4926c2290e25489e1148b711fed42ce17187cd044200342a792549eeb2dc4445425184a222f273ecd4f1cf93486a3a844f1cf9094608a87050fae0e541288d211d4f1c4c114822116e249547fb854f0019348608a87d7072a1d743989515135f26aca204251822a1f5c1ca875f0e0a0944065838d958632ec55f42518fae4f2438941158e0a0e349ce8b25163e4ebc08a8251044e0f149f390b30816383458c4251a73a04543b293af164a5084565838d163e28544ec8a510e0a1cc45509315067641248968d210f3a1edc32e924d04a21fbc3fe87fb0f2a0a34a4d90a1035205dc5b5425195ba13bca79904f24c208d434e80f9072e111c7ba9396822b4ebc9ce8b2528422b2c1c68b1f142a27645288a89135e4fcc75387ef0ffa1fec08a8399078e29bc209832510f642f424490470f6e11345b541158e0a4d0ca2a871304a21e543c982290442027c913854f011a508c1cb8077022a03e4a5f8d7306d62bb40cc86550d3a3372753ca8915962c7c50a89d914a21cc43188ea707320f1c5378413064a336485e848913fe20dc3db9035089611348248bd118be2da47e188f11e42195c5d74ea78e0a4d0ca2a87130452088492a89bf0a9e01dc6b980e502b653ec1b581991d4d26be5448b25163e1cc44d753af871a4e74a1093af164550ee33e867b18bd50c632d818d21b94eee07e8a3e9677189459d50b3844e42cc389539da73a0e349dd5423a8aa1c4c1288221072e5006088803ea777353c9dd8e84a73b50841c68ac5270f1fe4a7a53438e0e1f3c8ee50fb8dce1c924cfca7515864e1c5514251933e43ec12894309a93063432d4b85a25a2eac3ce8b8491f723ec55145cd89de352493043f395722b146138ac2871b5084382875d07e61f141c68add0b9a1c4c114822124aa153c2ab8077137e35cc0ad80e526862bb22e6cb2515961d7c3e2870515420cec20c871316462a2455083b71bb90e3638285cd07e61f1438982292842088492a854f00ee35cc2ab875d10be4e7411487c5044249542a780770aae113c44988950fde1a743ca809f2996022432a80e50332030c1c6836aa73b2ae44bd8abb02b603949a1c4ef2686030a6b9c0f128751736a1083f30f8a17345908a9d158e0cec20c844f0cff0fbc449828d1ae51736a1083f30f8a1d743af87050e6219fc2e6534381f2454287dc1f9133d428620c833b07dd17364d88a2915922ae453a8a8d0b9a0edc7cb84ef184a4984448872d10a61b9c0d78a3b015243ea79cc8f518871ba486d47e5847a3ce233fcd4f0b9b1fbc722879487e74e74a10875d0ebe1cc42e68a5113b228545658b2516322a2456e867f2a0608f468688050fca104c43e887b0ae61ebc3bd83ef07e621540bb94231a891f9611e8235159628544ec8a51088e104c43e887b0ae61ebc3f280f9035a0e5c59f8399078e2da4537818102fa310a3f2c4ef0c3e42846e385e7036228ea33fca8916462adc1a094848b9b1d74398940128421d743af87310b9a2a043f28a768b9b1cc43ae875f104e545437786312a26290450289c915aa13bc7cb93430d521af4209887d10f615cc6a7880f111e235c4b98979130a17343df850900be3f9433f8853069212bca8755139006277443f86c71122166c2318d0d0c2613cc4da8a2d1de60d2451d47058e0a020a9cec73128421d7c3ae939caa0f348455054ed8cba545aa54c89511221fe495854758622224aa10c8b710860e529a6d5431645426696086549097212c56d4fbf89de314c39585d913211386238846d08de004c270484b959a19cc56844c7898e1d743af839501061c4c7df8221109611bc236847121324bf6a108b7aa13321a49a6484b81061c4c7df82210452131c3ae839525fa47844238589299a47842a3822102ca058c1fe885d0eba1d7c12a934d10360224189854b109642629a6c01723923f044cb89950dca535297ec4df080205940ae82b510d201dc044854b29d93efe04187130ebe0e544fd94a9066a057444f840889c3111c237847109c121a64348b4c89c347247df8fc1269a3f4a263c75d0ebe0e5404187310e2607f4a3a822904424b04a83840b06ca0d84270889f0cba102442e81bb25fa131c56c8ab315d229ac2ec90d2898f131c43e95132a7b13bc56d551390fa2a1c56d8ab50dca47e2270c3fd113a1382a83c4df02ca193444f8401056a024404494ed89f612aaa3ac75f13f651d49608e3b2953227c20054758ebe0b8c44f9474872b020c45c83950e2651cc9e4945528ae2dc47fb843700ee153c902953ca8af0b8ca2494a91fed4f263af883d276b27ec3ca4395917a22e43af80830e2607f4a3989fb072a2a8458c8b230dca4ed410f81f516e2222c423883d1092102c21b8b6500ee2adc2c4854728ae37b29dac73111721d7c041871328e62a843ae8add160e2a244fd822b05c6222c90e865d0d0e211c41e89bf15da3d849da8e8b27914ed6a538447276a515e235846926154f2624989d914a2162c2a885b509ca1caca7d8a3b0d56314a1cac75d0e620e5458a87e515b10e563af808311721c4ca3989fb072a087c0fa8b711116211c41e8849086e01dc2c485471bda111c1fd93c90ca9444e44a86c728b537b6204831302c600521cac75f1172))) (q (q (ReplayFast.packedGroup 6 0x4912a07ca8515664d347b84253801a55245b8883d05523d5c5b08252a61f3ab498789dea35f11ac23493d30aaa2054a148796a1c73fd47bbc4571eed330ea7e8e8487bf01945b4897307bd1b5e40684f50e490f7e59f85cb19850b2e59f85cb039e1b5a129d21d13bd02f6960917880af04543b980570596557445c86870f8e020c44595490c0e183c3128f6d032a0f7c8d7865521c601dc00c80bd0d9239ac21a91bf04a60e5ca075399a58235cc0789398aacb27fc06d5561a3c250f2aaec7c90a9e174426986850b114e8615e8076a73b0d2451f49cb8132026c24744838caa48cc128860f29124e82165c2cb022a015c3b988b90f8e020ca89848313953f0696c87c71115272e44a8447248a51a2241c7c70106544c27f88270e62120c4e58a7893cb004c7e049cb94fa28744f289a50dba2244606880f1396197433886752a924e7406582bd14ea01dc21b888a89071f1c04187310905556e2c78724aa9f163c3694483aa26120c7428abb112a111c92244838dba22444078bc528b6532424155138f8e153c2e8868b0b11272e36a86d31a0e23c44b585cb097e15b437d4483912a111c60686dd0f8e21d43bb84ff104e3a1422c89cb2a26120caa795598a9e554e2e88588aa9f55245469245a87a38a49225549801a222a241c8f111b20ef432e8b710daa338c15e848300963e4c100826caa8f25ac2e5543d880610040ae945e8597045402b8773287a22e416586a914f9526e91286fc91ef1abc3568b3f11fe526c47b8f2d00c200148cf80d91ec9526e449880f167e23c45b48935064e44f2165c3bd0596526aaa1c447089e2aec7149420a9371aa4570519f83ae4a3c36d856925890b2e3e382cb013a026404d8a390db619748cf42cb8e621f1c27f8827293627cc36e945b178a21d43bb89cb244a0b2ca89d5131529526e3e388270e621aa436e945b178a21d43bb89cb152a526c25f86fb2a2b15cc66b549b8d52544c5f3949aaa27111c2278abf1ae2543e7148b70a9371cc4a5f86dd28b62f14a4d55038b961b6aa7ac6ad0d5e2cfc5b494f38cf2109c43e54bf847a203c941549b8d7a44dc5b5548595d612fc32994758ae61beaa2fc2a900ed49b6213926d10f9455e3dd91572589516e01d80390e5550f608a9356a8471f1ca1082a9086a2d8490e898b1bbe4f148928407037a0052a10cb7122f1496622b8892a417153c2c44f418ae221e2252c42b24b1015e08a8773104e1cc4252805716122a047a0920b28421a1c4218e851ae22b0aa10cb171122203c60689c9140a290427f899b15fe35ec9ce92198cee48629cec06516d225cc59f85cb1a0e1b6267cc731095a33e4041520b95022c249b0920b1d0a2b0c9ce8894a75f2da44a48f53167d4e7621984472aba47ac5ed815d02ca50f491ec2d71811482e5728b17112a22444078c0d13922814520899b04723dde92d91689e83015ca2d4a19a44a27ca165c3bd0d5e1ab44478457206a23dc47a89f304160b2c16888dd04da27fc02548f78d5e3e4a11cc4bf0f761bea02dc1d50db501662cb914680af129408a93610e62200c9058057112228744f28803266a27743638c790b36115c0d8807f12520924309923c80af4d841de8803069a18c499a8891047e27747a088750472016402b809900b6025c04d8a251eee12446a781fd081610b4514919106d2252c06283c70252286211cc6c70b3608e411f823d100607c44968d4f0c2623dc42b4f418d8e27744019335047208fc11e8891069a1a743188f41244e29327a0c59b03e224b43098857273a23de47b806305323d029cec3e107c63264a2f48f7927e24b447b520b822a200c6bcd3571121129608a9361104e1cc425288751af2290450289c916122a645409115041a0edc3ce80832416272c5725343876e1f044bf898311da035c7f78c5706b5272e10683b70dfe12dc88a8571133a272c406939d08b24d0a9cec3b711e225fc3e0805f258e0cfc4d95343a44a1f044bf898311e223b468384210915272e10683b70dfe12dc4ce90350e4a1c9c44888930b3606c40f88a3b1f0e272a905c6870c1e222c062920aa4c3035c210835e9af3200c25281150ee61cc4448869d1af21a1c32a8843010648be303860f0c4a3db26bcc87f0d8e0bec401889113ba166c01c8ebb26c218c49308bc5245e28845388a9103e235e481a844f191a24b449f8f8710ae23de47b80070a7e1e0c3c687ab05e948be17d81b10b3600e4411922f143a29e4478807f08aa323462f892901ae00b4124522f90460bec2cd9063089e4454106922ea62b0bd43c65261a6c24982977c95f0981498640189c5147a29fc54b8ae322ba1764448833f17be1af443f89dd09e628ea8acca7f19e62ab2252c11526c21cc431884a522b229345878b1728be2a1c65a93e5153e21fc4ee943507c2115c41191150b3648be0f886ff0f5224b449f849505ea14fc5c851598e6204542528ebb245e290450289c916122a6454085bd215a11648579159084608341af818116d23e5c59f522f822a200c448869d26ae489e6ca922f172942ce43e8d9527993a9e2a5808899934bbc1c293e6872b0ef41df8a54870f200c561425181d2183a08ac8bd04a20454382875f0fae0e549f98ea7070d31c68599226870f1d7c54487310eba2b7458393f30fae2764528870516321b94930888b108e) (ReplayFast.packedGroup 6 0x53ec8ae8bb306920d1c2a18b63096e13cc2514c11822a015c58886dd172e3f0408a805718222c94741887b0306109458c83e116221b744ec8a510e62194429a8b07172a1e2c37e8677100e3d360f28f4c9f832dec91989bf0562377c20381bd02ba3ca67159582972f2c9458887310cba30445e88b97159530465928e8310f12e5e32e8b2518221e74715819718a21bf45cb8aa0982355ac7e095831e5226fc2aa8c109f83058c7e0909920870aa42034fc182c6100c20381c1056226fc061865b032e504a794d583261626fc157921c9cfb0aa4ab58f57243a26fa184c3090805359616c8b6c9927005c85848f79e52215a22fc01901e9015e47b8057162a53f465a412192460bd202bc11511ee22e402b81210d3a552ca3d869d26c221d43b588270e62117c3438843010635c4445860f08164b64062855f2b36532465a8bc528b62a641d99329005a00c419f88951122303422c84571aca2cfc82192c488bf1a74967412191ee22e402b876b022a1cc4090845f1a06569439883e116122b4c6818a3d26c218c443f89dd196a1b1c17d859b09d207c4496893f0ca231dc29a82f5058a1e0a5afc33b040e2d7c649885688bf23dc8458731022a015c3b588b902424d8412d863122d2508c4018fc10caa506c307884303124f544458d9d237e102ca2d887f196a39f411a845f072e026404d839909213f06318880328b63f0465a542391ee422ca20516980ae1dac47b8ad52116542c363508b91721cc408a80570ed623dc0908b7b211619543288163108620f4424888b086a4b641fe83fb284e151c65a8997241e0052845c73100ae1dac47b959f2226223c9f54fc188be28c425e908a82434d8412d86310cba1a2c5b88687057a508c0908fa19a065692090c87504b6209c318945b1f42532465a8895181a2b5457f8ae5158604847f14fa1a8b6567ca3f945b097a331484585f722d22154a2d8bc515fe2b0c7e086ad0d5e0d347d05423a6c20f84a118a3d1a062b4c5848afd11264e3c3928cb50d5a0bec27481f1125a24fc17a8c76a8472f14a2d9423299232d456a8aff15ca3c7c25e8cc516be17f40fe8a99018a359aa11d45b2b3e508ca3fcae5146245a2a11d45b178a12f4662908b0bfa17dc0fe80c510aa46447e091699006117a7e0c4bd0bfa2bfc54c8b5f01aa44cc64ac5c111b655fa47bc8b911ee32547e09168a6b71f1c041958b2a913f067e0947ea2d3015c64a88f7117251fcac79420992b23dc45c8057022a32548b495931f831f1c041935b2b163f029adcb710c923f528b4d35b0f8e020c8b4888b0c1e211c41e81952416403403b51698ed6508c39891692b21508e9ad87c701062254223958b24894d6e5b8864911221fbc5014c9591ee22e402b8115192a508cac951af907a1e5264ac7310ed6325444a91af2a8645a644a8891101e303436e945b178a3a1455c8c59198a0b3c8b451af8dba46ba090c8ff128204828b4d4c9157e2aec78f91b122d123de47b935aa267215c89986feab1f0cbc3e3956b086a563a47bc1151172015c47b9356ab4b51a444955a3881a0ecc24448f78d3a23dc64ac7c701061a1c32a8651111648cc307854f107a2084a44843527a923de398876b192a23daad0cabf06762a52acfc6a915a123deacf93eb11ed32563b587310cba23dc3548c9515c1567e34e86510a9e1f1caa48655028a23dc36e91af28b62f143bb8875104e223c2cf880f2b3e1abcad084bd198a316484582cf11d6235c59f8f2d1206261409055a18caa051455d93fb1521567e55f93fb1529048636e945b178a12f46628c590bee17f43e085df1f0e01842e0928f040e144409080d891ef1a7436e91af0f8e1ddc5688acd157223dc328854f2a922a3c19d88572b3e223c3098724ab3f19540a293fa91ef2ae43458b7111ee542c44948f7857a1abc3568a2d0dba516c5e28875104e203c46b8b3f130a23dc547833b10ae184c7c38bfd03c64a5c37f85710f8123de407888f057a28b412d8827069a003411193e7154a0e9c47b51af8f8e55aca108435065e0aa4ac091af243a279aacec17d234d566e65a8ad4ab331ef437e82cd10f5565e9f28890ab17153cac54097813a025c277850eab2b13a425155939d0a2b02ac8ce8515752d7e25e8b5e992317f42fb80d71921094e3e58252ab1f0aa490e958113bd117e43f89dd0d8e0bec2cd81f109d206c447a892d127e2ef463b81eb0492117c17a87ab05821bf2ac6c42f20a9562e4238588ab13088c9a955878116156a7d0c8550bbe443c0f181e52506223c40783f707de23ac0ba8fa0ab0b42bc62f5583a78a560c00a4279832e46a413c836aa60f00749835583902e0ab266ac557095633547475581842e0a9c174557f80921442abec557140555ee56d8c9515d555e65e88ab8aaef02fc1b7557597a225ea91acb0f15b648d457555738a9e4792ab8c19700ed55be4f3867313c1318e6318992a0af507c82b8012aadb46942a78798aad7155c9e2912504e946968d28076aad3449400a51af85d248740fe8217198a2652129c42f065e0aa411182e880af210c02b8253162a200c8d78890aacf46c4a07c6d316d2163c4b682caa35f015ca7e425380ae53f4a3f81150ee6015c45c80832a26094c54e91af281e49140e28469278a4f4a8d7c057117204543b980832a26094c54e940f235e)) (q (ReplayFast.packedGroup 6 0x1da78fc61f09e62d0c1c04e7d940602f2695ccdb156d33e643d925b10ae109447481e7174b24741084b9786a61bfa5afc50116011a064bc868094330e8439444f1856207ea1c2c18f03220daa131ca5b17a229b20c2cae70a022baa08acba5041e2d7a02bc05704c61dac56e88b9070a1a7459181150d0e3f0420588430106061455094e52652138e42a8c52830b22e408a86871086020c131876b26e1045602b82630ed62b7412d83850d3a045458886dd164628544ec8a510e622bb425e8b07198a31648d88f1f059e317c47488dd030a2a841038f210bf6033c06a8f7e830b045402b8b110dba098c3b58add16462bb41c288b9160e316434e8f1f198a0b3c4ec8a51236223a448e8c5f121a096c318834d030a084456584e3259e102c7e0426380ae0454591838511721dcc58384ff15121a7458886dd142a294439883bd19f213c42f686870c1e3f0430380c50816189453781d71bb627fc7fd86d90252048c0d682f104c6097c37f87272042164c78784c089e3045402b8b110dba2c8c544873111721dcc67c8aed14322b2c9f98a1309c64d6c7e08b190816003464684f10fba174429a858889c722e408a805716221b747db84e29433015c08a8b23070a22e43b98b0715120ef4398869d15da46c458886dd19f221d450a89d914a2209c0c28aa1253a083488a8571096e2e5c3bb8d2b2686111c50c4b9796462c4454486dd15424454398929d0ae20ef44ec8a5116322e5c4118e7d11d134aea899244830b22e41c284331a562dc432481850fbe3f5279ec0af01b5373e2ef80d8992b314432e8608982318948f94b538f9255ca41fc22d03ee55b21c2c057022a2c4436e8385107e30447db8acb08162c8c5a98aa129ca0cec79e83591512031467c92c70c1e2b2c550873118ca1dac56e8a1513b229445768b07192a19c45af4b5380ae045458886dd070a20fc6088fb708162c8c4ec8a510e62003421c843b160e1f74951808316a6195430782511b3a031407793d506c626fc537819d237e07841df81d70246124424582f11ef60e5c11a93bb17f92d4e41f8385001a015c08a8b110dba30447db87dd0106211c2c485350abe4d6c58c8b07069a2b2c2058b230e622bb42788add097a373a278cb070e622bb458886dd142a2764528876b15120ef4766933116a619d47968c5f11d224047f7937904023c842fd8857069212ec06c84a303ae13c4245844d167d3fbe25b85ef10ae0d241a38b629f6f2c8c32e86870d162dc400682bd1929304641f838500ae04546088385107e10dc21a92a300ae2dc45bd89bf25b21f740418433022a19549ff865107fa0fec0b187730a8e20f4424920f2615304696c87dd086e10d49518b7116f626fcab98b23086653947db8b06907f0e1441f8fc109c7015c5658b07022a2c4436e8b23142a2764398865d0d0e2dc457682bd192a0d342718c8d1fde2d4e3988a1513b2294441384ff0ed62a241de93311822422c0ea84110db62d4c245508b98be2da4478896d039e540a64acb070e622bb45658a1513b2294455094e527e6103419d8f61142631947a8876b1706270c1038add2266325464844e396462bb415e865d159621d458886dd142a27641a684e31fdf1dcc56e825b044612f466293e70bee2adc7bd910f074e078c75944e3960e1cc4576865d16221b7450a89d914a2209c27f876b15120ef44fb8ab709c612fc8cf93790bfa29bc0fe80c5286d138e32e84e32362075420886db091616442258b53889a2d4a271c65d11da260c3e08e110dfa12dc0fe84bb014e138a41fc38500ae20fc0c28fc19086222a7dbcaa10e622c4458c8b2310461b7450a89d914a22bb46468b970cea317c4748e7d0ed62b7425e8cc5040e3c842fd80cf0ca22d8c29a95949cfb2a845888a1513b22a249f0820d096e17d47f7835b067e23225cbcb190e622c446468aa110461b7450a89d914a2209c5cb4d2b908635c20c2c0571632045458886dd164628544ec8a51104e1cc432e86870d162dc43468aed057a2c1c6468185154253945cbcf61265a2b743b58a8927c2083499884b7182249845b489b312da1aac16541858e62015c57681151622323415e83e110ea0d345cb81850806101c22382d71ace478c06283990bf217f42458855097a075c56e8a6f0ed60f1c9d9418580ae045458883e115da0af45918731191a0d345cb86dd028a05940c295890ee506161a68731057a0f8450a89d914a2209c27f876b15120ef49988c111a5607540c2848b018a111c6f14d2b98be2da49d788f112da06c41654c11900a1c942cd9566972f27645289135129120fe3e38fc116e220f473e438580ae04545888b23164a20fc2058c9916322e5c1c2908b087e21f443d865d0f3a48cc32880830906183c12887ef0f220d944df81fb046a4cd25cbcb9710862c942058c99163248cc5bd89bf056246ba5cbcd2b164920fe02b8b25022a2c4436e8b2313b229445cb8c111596104c8978c990f3a3a0c3dd87bd211617b432a8145160e413462f88e916d2248c4808937107e2a84a728f3d06760d649898fb7053520fe328854f0caa48cc0418483107e1e44307825110424f2c4df508b822a015c5888b25159644bc3de87bb082632644ec8a5115da496c8458c5ea59f00141a381e529d545a61fa844d029d422e4b08aed0dba28544ec87310c62) (ReplayFast.packedGroup 6 0x183c30380c501de18bc3b5885d07ba3cc474f865319aa4a0453f89f71559335657f8a671ade2aba329cac125022b0a165c11100ae22c49b088270e62197466a839313aa28445268b0f15922c1458b8aeb191a194c2ec84bd096e215c5d98adb068e0d243b58277118a2a1c4b593311d9a0b2c3558f9299ab197408a811100ae22c41c98ac910ba3cc455a83a7068211245bc8a6d01de0f44955411580ae22c44218083109204449b0873119aa3a747cf89d5142229345878ac9153e2c1458b8aeb1426323408a8a870ed62b6a7cfc3932a020e4489787a715322bfc8058ae49d3b3a74773cac9153e3ac620683b306764ca274ec655028a0e4c30780c510ba08bc6d188771d3a514ca554cd5887e1cc432e839313aa28445268b0f15922a7c58b840d1426319419d8823150e07f43b59593265a2bac96082e9051a0fbc2248a0f90ba2ad2088c8430221264e00a8ee689c311bc7568088845f44bc5a38a8c82231384041811100ae204c4588847132610fc1178773141e1a7436086c3114a560ca648cd5114e482c7658eb118c13b2e0448ecb00ee039c3074ecb90924bcc15195409d6342c400992511fa62654019898b12a60ecc5d5902b18a642bc82582070bce2d8a66ac6c30d82197496086491d625132507c993108e138404180571026283c919865524163b2a507c731132608bc08880570ee622c442484e10106204c32e868925821a147ab8a0f290653345878ac9153e1b7420683b30676319466a835903fa3e7ca4480c5276d5336088899329d94ede42e80c304b2043c9db5483a78a513600980171f3d283e27092c100ae0a8ca25422f80ae22c40888993087e138404188130ed6283c36086c32b0608bc67788a72906557404492f300ee056c0738609033618940ee52f385464bca507c4e12aba264c04180571026283c91993998caa3b2ea448c17a7aa183a507c1110ed6264c02b88b10cba4e624c9c0571162138408888130e62283c3b5944d0d3a1b0cac194c9299a305c453899513262784019898b12a6275c2778c530766108c06890af0dba40ac39585e706ae078c76554cda3464b02a26c81317f3468c05e4a0f89c2044402b8ebb17f24b048bc8c17114e1b0cac18993131626044eb8423141d1386a2684e10ed6044402b88b108e6523444e94cc914f155c45354cd90264f143c9854f0aae533432a948929b65562a66c5570a9e1974326869b032e064ca6680f90186071caacd5832aed5336a8b93cf15d5523644f8056a89b015c458811100ae204ca26889f1d5a53343ca82af22f21b043618c17002e523463054cd90263ab432e8e3b08020abca6686c10d86005c0098c62a99b204c756956b283e318aa46d56f21d1138602b88b100ae04442708ebb10ba368c798939907224f6c36e915d17ee29e29ccc85d201b545c79844e180ae22c4088900d00ae1384ac5815d2999283e0688a0e89c338ec02b8813278a1e4c27085792879403602b88b100ae1a5c5fc843f10263d5c117807525e60a8c409885d113a4f1479892330caa5224a464bf9a89a015a088c8430222020c5fc900d20db01c46b9500d8ed6020c02b900d00ea1a14ac5500d80ee4dc41298813116219746b282231eae1e4c1b7855701d23e7a5fcc1110ee655745fc939900ed2fe602b8111102640345fc4f9faaea275a5fcc85d0f2a0b5c969411190860442239cadb109655e213cc0eb2781044613c80571162204c2398bf900e601c4983879502221dac7cf957701ca532cabb865501861a7407c8cdd20da1882088c057102611cc5fc8071260e01cc13c88b102223e7c02b957701ca2174a5c411197f201c402b88130f2a11cc983807304f204447cfd5830d86522432a411181d601c415994cb0112195434e80c301f2044466e8f9f15752fe6239827900ae5564a9f88b110263d5c11193c50f2a1e4ca5082d917f1566e42e8aa6aab3015c409808304f21dccaac80771eae11cc45893c50f2a1e4ca5082d905ae2fe62ab8bf92aef275cab7957497f355dc00986c30ca911ce13c80571162204c398959b00e605bc038843102ba55848d2917d17f2111c238879305624bf42aa855713ae279c019895312c6262c4f1956f0dba0e9c23985d9097e12dc86f8bb311d2292c6a3559b84f2562c129959aab17020cac58076ab3709e404187732ab201dc02b881305524cda13cc057116209e2604c471275a005c00989e684f3015c60482790ee5564eabc8ada84f3564c0cc8278ab2b21741ee4c098ed6015c34b88132b26065c0cc879518120dbaac9c6972a7d5646205887d18c1563e76d89eb13362ecc82c558981da4802ab3c7fd25060bbc41955138f66544c62f554393762d8aa89c02d06b63c8437c85fa9ebf1ff44148f5f167d51fe154929d28472d844df5413819e270a9ffc90711e245dc12453e1a772183a9e5c8551e9d4eee36e8ba313861bea9d9c5d91da51a065ab86fb041e1a029a1c60b2686181a9bcc8e312bd4d6e65a8ae4a6873db49954681897e270c03286811ec1169e2ba85d50b4e1e4a94ec2a9243907e618381f904b149863128606a48b1aa494351af9a9e2eec551513396a2222a194c7d501260ca495287990b5a209233fc44f081a0cec33f48f382ba23cc8d251158a8e152c27e4fefa5260da27e0c0eb16a1015e02b88bc9f6f17542954f7f8446)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c560900315592fe6009801521e2262a423d38b190e2ac2421c54f2675131e9f4812088e722fc088c1110eba11cc56c8847098e1a7460b9508898f0444423847300ae22c4421883d17f2131c8ec956b0f2a4f4c1588e4497f3210c02b88b1278a131a4c0c85d00ad211e02b847302222b1c3af950c88e7044402b84731162260434e86c10d86305c5fc875d0f8a211cab480170026506260bc0570eba1d7c3828c1717f3015c45884c693031cc402b81110ebe1d74239885d17f22604263c843098d260640987c523b255ac3ca93c50562391400991c912c600cc4ca898112a6279c277823f075617648a88c53035e47e439688530dd2436c70f859f11e93916238941f010d2fe602b88b100ae35cc5fc84c69ae71f6c3f3815d21312fe640987c517f1305e40987c50f2a33bc60b447380ae22742394c17a6e23912239c057116211ca516c1b3030e4fb2239c05710ba04443ae875f0e6235cc75c8f3108e628b460b91592a324ff443c887d005213bc2b882d11b621b94686945b0e563efc403899123ee3f2a60bd0712a024f6c1a083a7182d4566a80844927b53ae6088805710ba1d7c79881110e0a1d7442187131d7242a611492c126e13ae602b885d02221c14421871303fa1d7ca8b8da31d72197430780c506b646aa6b9c1110e0a015c4218713107a21743ae875f0f2a1e4c9e4809f05ae07dc2ab953f0112532c6b980e50caa030c0cc80f9166611cc9e78abb29163b2a35fc1af0d7d41c6a31887d1b621b942778bd10e5649ac53a4c17982e4fd47654feb8a8e01da7a6c5790cb53b2e55d89911d662a9a60bce4715022abc4298b748243305c32a411180ae22c40908110908f210c89241118222211c5908b0d0dba29243988631291a507c421883d261e0e3c58a4d498aaa36146a48b4e9cfb155473e484780ae22c44234e498dba2ba42ec8c87158d361671593c4908f04449f1884702222c845868e77158d284e209912f07de1e747f5484780ae04445868b151086020c4238813158e2c845e8865d114e482c72486c3114a3614ac189df1d962a14509825115393b2e42388430106482c3b59371087e3b2a724c8a70106204c9cc4e4795ca2b0c8358aae9b0f0d1c6cd4cf9875608fc1a08e4697270d0442b85e50bce2e245a186ab1b8d28b604b8a2c927b15bc16681831f8617bc67c484b802a005c4c5465386724ca2088c057113a04422ccc7ab13e50e3e6ca8e7b19321e9c90d80290ade102c0c182cd0802317c14689610f0a16643c54121913a015a08ac64b20e1044602b88b1022a04449b088270e62217409084ff0ed60e3c329884b127a271451e8a0114fe2c3c5718afd0722456455683bd266208fc2ec887d10f23e64603925b0f5a422a49ec0570ed621744588731127a27545088a4d15d62c14a428ab5150e0e9c998823f0e56456c279915d233a0d0c5258a3f11d21aac8d8493d80ae21743988e7b1b2a00a42b793db074e365432e8c990e62486c166818308161e9c1f092270ca214d43c5828d03ca0be414c84011266111c4e588ec90974d845848b171482272457f8ae515022abc13883a704721764663899b047e563c39586190706496c22890a88ca71dac42e8843010622c43988b3b07ba3a7c32980c519aa4aac94092f28ca7183c6f9836d043a4b021c7c1210ed6015c08a88b102221cc442e86531d760f849b0838f14fe2a5c55683391c910e3e49e8ebb10961974328853526c20e3c64c87a72436489c5c980290ade060c3c582cd100e28847a6493d9d76361c6ca884b953e2ad4543833917ed194e58b8a990717108caa8412180ae21744588843010604449b08731071604841a69371276e48d4a41884b127a194c582493d9cf6326490d93db127a00a425e8183059a28c447484ef123a44ec395523595a62b8c55684ef0bb24f3c848c72b1e130de442b4271a42a2c5a090c05711621cc408a885d28de0e2c1f0811126c2194429a82710242271451e8a0115a62c3c57e8a97155a30948bb8c51168e388c403880511e219dc3d78c5e824348d47848a8f153e28844d48a95127a32643d3867909de10943c58c5f02421caa784cb9313aa28445268adb156a4fac277833922ee387c402872b10ae2cfc122909084e31dcc12d88b126c2209c446873116122c5c54c8a4113922bfc56a8423076624f485782710cf24fac2778c5f16d21cac4c3893705fa469c40891871fc10e2e02b88b102224d84398865d265a4edca4189c5147a28045698b0f15c62bf4a0b8f0910fa496c25c8c250d561a9c43c82d10715520e6ca957aa8a709141be53b796122b9456a84bd1e894cb632e877300ae22c408a811125821a14138822323c256346b393e707320f440628cd525563654979cafd155a35bc53252ab960a2ad46b78a6c84e322c49b0873110ba09c46c392359b2a27545268adb156a2a7c9f584ef067245dc402872b2163215c825c5e50bce2d0a6c3cd87161d3e7e55c935518a53b363f7881b002a004c00b899527d6262a658d3ed002e32c274ec33b076610347aa88571286555208ac057113a044402b88b126c204541658ac915d6176442b8341141d194e57585d917662c3c6468a4d1422275456d9235290213bc61284bd0f561aac39582fd26b22daa165c3932a020e4473b9214822b0b2c08a80571162210c04181110e62) (ReplayFast.packedGroup 6 0x2c449ab8cf69aab4fac56e8aed160e13bc6aa53eb8ff248ac9f58ab8a8d722d45628b0b0dba22d4423520ba4165522a18cae51f1a2bfaa0dccaf1585506657e8b0714fa54bc55548978ff21aa444b40f781ee2c42a0bc01313154fb658e87f9164949be58587f9162127c64f882a3012649ba9ecc08f29454f262c387ec9f6f010c0458fb6a76f0c443f88b18a6bb00549ec530f8232030a950c4bd15b9493616e82df06dd465e42d8aac9097004c4254c8383fa320a8b6c0ef07aa189c8b6425590c6095286dc5a904fd39268cb8aa09b172b544018adc9acb340c58849df95ca200c576427f8ca24a8432d425584aa04444ef8b1b04fe39243b28ad9162a1fc43988d0c93bf09fc3828255158e015c4ef90db2a19277e13f870504aa015c6b2881d103e4f4c6c592330caa19440b081570a9e277c03b821f1e8d359612a8b21158e015c6c59233169e1954328854f225e1e746b24d8b84aa362a724c2552a36015a13fc27f1136015a71ad23326ba19524cfc0d7282509fe0888255163609fc5868b150f3e267c32885351d012486490821099d71124a1c499f84aa2c3402b811116362b1c13f899f0d0e21747248ab2933f2c3458a879f225e2c8213fc05704fe19442a7899f0caa2d3c91981110ee209546b28b51110e056c4ef8ceb031208641b74ceb84aa015c13f8655158e21745598449068205146758a9c9acb522415693d284ff267c5b887d51eae197412a80571c6a2ba45868ac7022229245068f030aae277c42e80a7156609fc54e840d198e035c66b89c31a1509fe71a876f04fe1dc24cfc255161a044458d8b210f6244bc563498196e2221492644c7a7162c4c9708a9a88e7319454c425580ae226c12a42b98b5a156a12ac47300ae04446b284c70e0a267c32a8651261e26049e4889f276e221c0c58439001a1c4c19b92a30a8e088412a82b9062652429dbc88b179a1c1c9db4bd98c1e41b45e68bd911154fa655889f715054f2632886550e0a227c9e4807300e2062c0ab815b066e222c38393e90ab6024443482b727254fa600e946b0e114f265e6888b0e260b8c21e530f80ae267c2398655028a04446b284c70e0a1d9442e930f044e1c4c5e68887276f06241b7539996f2299a99dcaff03ae299a996cac5157243e4561530f87e654e4224930e8c77089c31d530f87e64fec9ca499f88e6131c3828b710fc6493402b811108e635942638705261e21745b887e3133e1c4c0fe933aa61f2dc43f18705044a1c4a916c6870241456e0c381da9b0f10e48ad45279582353456244c782221dc46b2876f08e6015c3988d87245a194442e8535098e149a723c3a7155d149e29393611c8e211c987915d06824e645564527a6c22b045628ac30f3e31fc6a687f1265a0b043c344c78ca2506c9b08731098e181c3078c11011e023429380c525da3354615939b276e222c205836506c63c94140823516ce2c04a5b93bf9bb629a29dbc5350f3a15ec3c1855b09263a045228a091562201475c539b957e2a8c6b78a5aa45b361c088877108e62dc421c822327ce0af4343865d1aca1cc49a793bf24594c3e9cc8ae2a45b4d849968e47108e4c3c014922d10ae12642ec93c91a8d4cb60149361158227bc5628a29157e2aec5618aa326aa1e7c25b87f11bc2559c5b38bb31f262e24355861c9b0f04446b293610ede11cc02b87311b0e506c32a8145245e21746d1946f265a102c445879d273610349f4539b9b464d845608ac5151a2a8c9aa939b16ae0d5408480baa65b51bc6d1932d15762a349e393b70bea0d62996cda32659391e9b08e46a7372b044f78ac514522aec5618a8d0f3e4e6a6c3c473110a361a6a3c9f51462351c55353e9a2ba2a429e4c4f51a1d4ede56089ef158a28a455d8ac3151a1e7c7b0939b9e9e4eea6c3c47316e21a1c32e81111aca2604a378889269e4e6c6d18d86a73700a456089ef158a28a455d8ac3151a43bc6a64551811e006c2a881670cb54a5654b8d1b252a2a6a9ccc7f1145d4d4e7fb865505c6062c03b4d6588e604446b2877100ae1f34382871318e227eca23533b98ca54928accac514ea0c948ac4d6588e6359438290db8f9a436c3898b71044e3fdc21e818b0ca93e767ce8fcca65b48b41f8530f90aa0d041b78b87154d24c6244848b05da067c4984d6580ae226c6b24d87a45a361a935caa71516316c52c52358ade51d26d9c6dd152d359602b84731c6a04443b78db308e638d44c08da328de47bc9168d650caa05149fd8a97231e2a426b2c65d16e21a343ea8d651b0d48b68f7948b0892463c55651f7889247228f7cac1231e2aea6c3c2bd1396425c54b89e9152a2a444d486dd0bb2335c89b915d1d8e12dc6c350978676319420695a303fa0fbc18a90969b6709fc32a9233169e19442a7954916a21e3c0ab815b00820054125939a84ff015c5b8868b0d1a2214444822301063d5c8fb808f0baa47bc503808706de0da4070827f1b6547de11194a11f7e004c9a9515b84464f9a71ac6870caa131c919865102ae153c5a894889aef207471a40c1818235dc32d85790ca943c6919869721e1456653a9105154543c62ab923328624c1a86dc2251e8d41c637386e9118a28fc7e5861a933f267c56287f115850ab615694db01113a063728e809f7f15545014eb9868248b2221cb6d05b2110a60bc9c5147a)) (q (ReplayFast.packedGroup 6 0x2c6c206833b15d2292450689d116522c34a0980cf06b153de3fe88df0e4d504e206833b0bb20d646d0820f040e504ca7b87b3277553de62f896116c613cc9fc54238ff62cfa9fcc4a30c361a9c2a153f790ba4f72519c0a114662ba281ccb1b149228345948b0d0f3e4eea7c6c0a1117d28ae06785d91d8e4b1c103941300ca317c4b49542935f028412a8827145626bc45887c7207226c45148ac715762afc9aa8a8d15961aa41d98f8d0c3646c427a90f127ee0cf419f8be108b228fa9fbc9ef145226c43bb887527ee2b04387870d03fa12b41ab903f19ad4fdea8e92c7000a041c7b150f188ae203c44c5039814228ac4d788b10f8e095466190f120722a5433f8b06a07340e463281fd276619fc36e870f1621330e6618b22935f28ac4d78abf158632ec4588acaa4431b9439a8ec7258e2ecc62f88f1183f201c123938e935f28ac4d788b127f128ce54e93f7162928ae05094231466242c5154a33a9ee28ca515c7771456047405086312a32307c5818b05138227f451c8a952b420ecc209912d22ba1b9c628925b18ca0d6433d82cf019e3ea44604d218f8a4f1260fd2210eee209c12a833b081a34841d9900b13aa284452685d918ca0d647a781fd019e547460f8b0eaa3b1cd476392c71e364eeaa8ccae915d626e45188ae115220ecc209833b10f63144826835706b219dc16788d518be244c4818923259e036ca86c0ab053528ce5158a3328473fcc5644a33823a0284519942315fe56849fa5423a4420cec80593f5162d34868058b2094672ba457589b914622b845488ae5076644b4209833b0f5a1ebc779904d06b2179c7de4a2b814254345198a2b15d62174aac4a33957654049aa8a5b18b62a32515ca2b16062c1454a95a11466298a515cd2114564886abc8a9e94570cec5154d2194da402c52b4a2b945610345c18b2091f71f3438692210e1d028605095932b4a508c42d8d2111f5508e562936b1d0927c63e6870d095a27c49158abb14b62f4c5464d55881a342a690cf23277927c69c68ac48143564c69095a5014209544f8941b2b5609540508d2113e2506cad295931aaa0f54a8e8b71111222141b5836901c20b5c10e9422a8371f34638870e9aab564c537885b2b6e2b2a4f8d59301423484ad2825527e656bc19489f10f9a54624f8d5932b4a2c7c12a80a11a424fccad7832915ba1cf442d8d5486530ca43e6870d0e1e13541128b7126a50ca61eb862910b6013ca8e868b0d1a2dc44448885065256042d389f10a6611043cc4d2190b63482863d36110ad348612a80a12b4a564ca0d952b1a42431aa8ec6290ca215d4aa050c7963e431ca8e9487a90e1cfc54450c796321b9458895a70e661e7c37d946b1a1e12b4314804f218d54ae6d1953f2b4a564ca958da315da4fd458c406f89ca01baadec22726e5506e42d95932b4a56e41888d4f157e506c56255bb94be32a455355b9959629bcadbcca9156d54fe9aa953eab6b56cc445818b087956ce2bd87e8ab6308a438755af95da41dc56555ab95da56ac58f538d889e4e3283bca6f20ee2a82ad6c2250e1d56ae5888b072b53356c56e55a796221ccca4353a5a74a2bb2ad2c8b50141564e45780a0ab1f24340a7550daa1a2bb2ac5d58b0e8a1cf4541558b95ae1cfc53b557b956a27dc5435577955627dc53e550d95422c94565950d14dd555611393e69187179c46151df8442477aa9fcef3158554761ea92b2a9071154aaa541d83fa0dc2050c0a115922164a8e5077881a0cec83940a190b222ec83b88590142507412a9577290653dc565548384aa5074050907710b2216cabb9483270654faabbc7c50e1a1c3ca0682290442495283bc8591176028442c941d04aa216c83b553fa9ee2c1a83bd077290b521455f50778196520c83b87c52a331c34387940d044a086c92a548d844e34fa910d40d242b52c404f8798814321640509519157d028642c80a1242a52341ea885b244205149c18b071556104c6e4548d90b65232910d2210ca9523642c92152aee4e0c6548aaaa42b2aec878cae11dc62bb2050c8591fe6028445d4ff3aa02545a050c859283a09540658ff30c520f5c027885b290641dc3e290f1278a1c3c27e82250a62210442687950142307283bcda3082621eca8b867327b64854583844920ed520e570953f29193fce7f995772af227044fe8a39152a520c58355798ce6545aabbd38314c53fce5708aed15223fcc52f556b833606dc0ee556988922962aacd48b154e297c1d28ae11fae297aaaac39b1fe932a61a083a5195155062208529095216a427e551f89ca16dc2945483889e520a910c65b0d2e15e495492210d35507642c941c96bf2c1457e8b5f160d06160c28ae2a9070ec47fa541da83a520c55f8b07160a104c42d8655155605146e454cd85c601daa41d51f2906216ca9f548390b6520ca668acaa9072f44a41553f8ce64f6ca97cc3715d9528e05f818901e9507632e94a32839549639c921aaa3721545c3836aa947528ca8ccacb0d52216c73a550d867628aaa84cbd1153d528e32e885b294553365e88b24a9472f44a48cb0f0dba5192a46cbd115d53c4657e8b0714fa2bfc7888aaaa90b2b2ca41cc371545356e2778d5aa8eb2a5c3cf8a98a8df006c15c865a9aab368ca378d5515822c4457e8c3b155951be573918f161551aea358d5527d7) (ReplayFast.packedGroup 6 0x1b742ec873320be33fc7a1861b0f6a13cc62f88572156315a194d5e30bb257b482f95e1065256a435487f92362339ca6489b5206d0ca6af185d92bda417ca9795e12bb6218405083e10c6232bc19495cf0d521fe48d894c9206e2e9c65989a0ab9f29bc65981030b7132be2ec873320be4d0483395cf0d5232bc8d889c9206d573e399934120ce3d0c36e85d920be276458c879f2b9d57b6af0952f2bd72c7caf493bc86531db49c68328abd3216c95855e790b62ac2af1d52f2bc22b845768ae70ff21aa4af155e5867211541cd8e9cabc74a1c7d855e1915e576aaefc31d1065576ea978304ab9f20cc4188323063a16fcae786ab2362186c476806509e624cc4b4853f0f0e0bd439355cf8bb256ac80f541788e2573a8bed4172b9e212c270c4e102ca45f2ae7c163142e573aa0bc46f275a11c400b9416ab9f02343618e452b83155c13a44e1903e0abc27085570f354ffe39986dd0e4a1c9c8d984f527fe2552604c46f181146ce39986dd184a1c947a184f3098140de2ec87330c3613d48d990f116b623c481b8c5eaa5f22d4459952f152a2a8461b903caa5f570458786dd10b654baae0d5cf1166576cae055dd87223142aedd18b138227f451c94832bb3216c55555d3912a224422387ef1d59573e459885b28d5570e4cf8356ab832bb48c58b06ab73277c656552f95d62ad4a84c33922b952d604681630caa196c2bc8e3b0d2e1a6c203819720ae52a42ad801d056952a62ab82b1010d51ae570952f154d4f8e08594b4830b06145764cc387a61d8c95949af8ce630fc8c640a181422b1c4d78cc293e3089c8ef8302935f02844d78a9d13e21b743728b0d162a4f8c3e68c7128361c163828712a8732dc432a5383995229aa181c28b050e0c0c12c49f181422ba4563906b2871225e0eb81d501b10286050869d112e27c4562885919ee2b2a4f8c85b28d5225e44b86e50dba028434e89af270621644f888bb2952218ca0d9471163152a642d80f693e302845508a912a12032c6d98a9910c623ec9c689f0a707028434e88b3116a573c42d922b2706570a44bc89710b6028434e8aa328d62b1442c8acb0ff24a1aa35c0a10d3a22cc73a8aca912f216c42c80a10d3a225c915cb071cd730cc55548979cd60284ae095d310b21a74a548897257939ae4d780a12b82574c42c95db24560f4c0508e6b10c6089c8ef825905063c941b4522b81425704ae988592bb21a74a5495b928d61cf49158adcab734e3491595b8a95352a458f55db8d3a3c067808aa0abb3574c18255d797122d9aaeac8571a3e546aae9c8b3116a216c79195d3160a2f8459255d38bb2321cae8d3db17a1542654a8a9f0ce65422ae0c0a10d3a2164ae055cf95da028434e8e849fe728bc646853e935f3fcc56389af113a330a988c3cb2621573658887cd1631572e0ad819aab931f3451995c5813e1e52695cd2b14dd41de00980172b913fce4d7869d1fe6571483b8ac52b962b2c42d87f9250e2a8aae5c8af159141de4d795c52b961a741a68859019641dc9c68e8519ce2b729c6c629009e1db42d286c9038606e46f45077869a41dc915938c932b004c00b80151329572e34e95c11fe622bc57555c9802a279aae3c7f115c957164d78ff32b8a22d456455c5935e3fcc34e88b3116a570e7428b24a0173d849dd4ff39fe621d418245818b0217527f9c875069a3fcc34e88b32b86402c7428b06ab871a74ae0ce8515d956fe94c87210c3d56de62f88e916c62474067835906ba0ebc10955af889a4feaad5c0d70cea17e2ad3cec729b62da479695a581ae17e2a6dc7b5041e2e8a4d7c0a1158e0d344d7507190a241c282cc02520b10f3e39c83ce91cf202c473441da09210722e6c7410b99529602794a4a77b22349de53df82c2536a968c01925a12f664c08bd8a30f02648c3531b838a4c6a9dbc73f27bd4bd62ed92f4898b0cfc2625341904e4eda74ec37f021604249a049b38e7226ca01cc0391d39544e3da9512a75f272c9d7412d97ae04b25f2c59f17c90f7e76d83dea0b33b6c82c531387624c4a1e7d1c1079d43be01490eea0b7027482d4d479372351a9cfc761273d33e63a18cf891e723cc03b505782ca415a8e1c09b23852ed601d8bb49f6f00f47db54db9aee536a968d2d102d94dfe377937e93db47044f6522f8d0e48baab3c7332acd443e013910ea30f008c8c355938ea6323a98dc08d26354abe11f92aeab131cd485645e18e8a1782523c34d148d54ae374952a97f3005c5fc4d498d823522a5fc739297d378e03a8de2aa531814a9453318dca4cc293ac01524e9395619c8e54aaf30ecc27344c58bbe1312870c3e121c15566344958889c3207c2704d9f8dd2367aa65c15d2995526619d9498a62f176c98b4f2387c23c8aaa1c6870c0d01662b18058a3d302448f451478ac6451a8f3c60523cd429625390a480cf0b9c033551d96d2317c59f952b16c551de62f8f6316c61aaca3b54139e92130a7c9c7b5000a3ee42fa86ab1ebe3e4c225831d106e1b3c24753f7858e0b3c46386cf10713d4e2268f529f1b026404d849094671f3438749af935e3e34050825515d22c0c54e8cc30676103451993f7200e504c36e951d16194fde9fb8a9caa831aaca9fc1cf0da954ae3fe82430e4d504e3bb840d067618c4a09951d8f9a37766ee870eaa33335c32e9352a827))) (q (q (ReplayFast.packedGroup 6 0xac44129337102a00540b1840716a6478213ac32908f222d44df88610142216c1fc82750fda219c4128bd3011e05944798b8d01ca03148f180750a9e4ce490287ef0cba331c5718aa724f229e2625cb0f150e49e455a43f990c202841948479104a216c45a83d304a609d40b28bd3011e23cc1fc8b8d26e6478c06287c90a9e31ec32e8cc728d52f4e0b2847b00264bf4201806727890fe60b2808f11e62e341b2921d1c5a0fe25c6c16501863a2482b48f381c2043c061427590c202841948479104a216c62582750bb253ec570883f986e2a9a412c817055e4cda13ac557065211e443080a1104a023c7fe82750d3a38b48f0858319d2281a412c01708f63614039956088f3216423c47eda47a08b4171921c8d9310cc479929d1c520224043924a88f326fc43080a1065211e445d82b1003210cc8f592e3080e05745a88a0b289220fa23cc86101420ca442d8bd30d921fb41b4836f07aa528c203840305520abc23d8479011e021c8df882501ca269e42180768fdb4784217854f08f2269c0b287ed0cb6383ca9d46c990c20284364822d247a0b94171944908011b2643080a107a6088c23c89a702ca1fb4ab683f91c1e1b24a9d8e2d0a9e47823f6c7ed27922e321fcc16522f2507c32d83f90a9e55c41b544798aae11e43f693c90b0a48cc7fe8cb99d161b2223cc5572a425154a58847919712f4e2198bd31e5f219c1b44bd397a608b417294491c512f4e11188f396e235c43e988f2943f1f646e949bf90b221840508329143e2f4c3ad885b1ce626fc00e8221173e01cc8d4843102ba469420182ab08f6023c2ad93a6937f39cc4df89e09ce701c41148b9e93c3478403b815d09bd26fe3ec870d137e1f644f049bf8aee133c2c19205137d27863868577099e160c90289e3186e2782659c5d10a59315ea438b1e943f21840508329143e216c5e9875b1a4232bc3e291250e1e08841148c572ac2478403b943308f638b404380e520ad315e2a784cf0b064814625c9e113c630dc4df4bd3865221840508a1f11752df61ea8b73a3c2478c1b5822901d601da50fc433115e20d442d8a1f110a1a2c3468b7128e6282c8f18165243a21c45ed82a128b21c5250fc4331ae22f343f087e302ba46945ed90c305562df423d48358f9a51cc2d1c71301061c3a0a8c73d02a1136e32e8489091e102c368883511150ca619488610142168c50f84db16e621645834ba78bb20ce41cd917710ae0d6447a86e70dd241ea5b9c7ef0ff23cbc4018b0115fe1f14690870f224a1e4c3ca8c9305ae058ca549339296a38b40e18e7289b7216426d4b3da3b6204226dcba709b62cf48c58aa0967b1aa48c58c332079136e43080a10652168c50f87ef174e17649f68b2526da1d6c9f28e2f195e1f1469091250e1e2cf43ca8c6109b627ec42d94b5156a4e3466d8a6c943f1fbc45a88af16e62c7c18887cd143d2dce45788b50fde1bbc3f887f92682573450fca1f0f261e54a0682a905622dca50fc7cd115e1d84519870d09aa515c96c8f748b47168c54a88610142287c58388af160a2d1c6598c56943f287c4494845a18a0ad22d1c8591896168c5d38845206e13fc45a8bd32b16171c6568837064a2a22422cba7108a40de656918b164921162d18ba7065221840508bd3108a4914544873f248a2a2450a89d915ba0c9441b8cd90f3a0e6c63a87610e1a12b426a92d911162dc481b82bd0d9e37542488421203d40de192883719b20e6c66b879d0cba1b44445840b2329168e42c85a29bab114418e848e8b47168c625ccad1541168e5d38dd50b461cf481b8c4a98bb31743865037915e22cc87d4c4b8e7a2f4c6254c5d895a4632625c5d9250e314a5e9c8b5163e4dacaf488988b4721645d383290b46312c8b0825b0dde465c62e867117a61764ad58bd703ae0ec406a8edb0252013481b88d911b6002427986e7120e2da4397841f11be09222d1c329108a168c5d34dd5974e427442c8dd4a1f7329c6288b1c9c9b171c87d4dd5995a216c55b8a5113b213bc104872d19ce39346ea5287a3164db284ec329174e427442c85a3108b32b42dc45a386e649143b185d915ba18a44228b25116a168a422c875231a12b442250fb9daa20da84ec859189631745e9867103ae0ec406a825b0dde082481b8128989729bc35492871f61168e2d184ad19ae17ec32e80c526f1168e027909d0a66168c62585d4841313cc87d404b91b2317c025820904d94de61eb804f271a18a432a81bb027d465e35485b8a06f01349bc84c29f63216c52c4e6196c62554a094cb38f3a1e8457f84e11aee505c6494caf8eb64042422c7630c52013c45d8533108a1c3262bc8b316012e9e5d38caf15c232b462b4caf8ff2315e42c8aec974f2b8457388b315da30dc7d84329aa5e57841948a2113d226a45488a95152e2a6c5508f950d5246c481b4329aa5e57841948b1126ae49bc943919683a7074c36a4329aa5e57841948b07277a287e22a95d8865357b4af185d92bc2576c43080a120be0ca45eb8a1f0d521fe48d894c9206d287e2ec905f07c218c44ec8a51151232bc50f86a70d562e9c3fe8b3f19fe1ecc3da88291e5a016e02d8b68974f0c941d7873319fe20dc3ce86cf0922123c20584471116377ca3f8b70943f1764399905f23622e9c3fe87fb19fe287ca6d882916d2398436c4ba7a362) (ReplayFast.packedGroup 6 0xcc673994d300ee0cc40ad884f0e1635aa3bdc859012e08bc44e86511f4636042c582b71162044432a814510ba368c5c78e39151e2a3454c874128f244bc3bd8d0c9c732cac6d190931d4628a455c87411c713a8e8978d25175538e655c8ac3154645dc27786e51de6412c3954b8f956a2a7c56484492b5908be42c82b711624dc408880972772183c0628ee710ba368c1c9822f10ee41ca04bc859056e044444e86550ca2057404b88ab9f465054aaf87e70467087c3874097913a194432a815d10b20adc088921110b20adc9b8889d088a19540b18233113e025a289c7350e822b4a1f9c0151d4508ce40c8ecc812f2164458889d0ca219540b1870902ba2dec08886310c1e181c7b681330262025c2a385a110d201dc15295ed080208cc9c94097a6c2265400a884b18c21d0404b838f132d0ade42c88bf10b2111444e86550ca222ac12a8b8f277254a46e1862f0aee21740dd8df900e2056c0c382b727de0fcc110851287e72cac6d1851b043607ec11a95391b5a0fca6fccbcd00ee222c171870e971f3e8c75848ab913a111432a865116f605740b18b8f113e1c2420092d90a8e265400a88aa971f0ff45c7888a888b37e442c81111162227432880911b02023432a93710242206c048846f02ba48c420089e1088a38e4933c32b2aed37e642c88bf012222743288d81011a21648a68121018a11bc91891eb08de21746fc9266a773183c30393b90c5e03b49085073965652ac1ac90728073201401c50378c1e181c31780ed206d57be5a38a9c9d9b206c7668735109557b6197828b05ca213a9d6cad529aa2a02155c01505564eb420054d387a24aca758d37127860fcc7589394a4cf4f0ca698b2b24ce4e52af4c1611b6d578e42c942eabc31d4c56947498e922c32aedcca9156957663288091011a360409055cf87264f469e88b0eab9b36bc55555c18f3e20c2ad6d3fb159156a6074953aab2f4f341c5c38b1b2a2a62abdc87d156a2c3c54f943516c90e2e6ca838aaaef174c4275571962a2c343d38b20a9572c3c9e694aaaadb2acc5908a9d19d204ec1ac4ea398c23f4c2118ea2aad355a452d427f84fe156c6db80731b3955868e491b719524942a9dcd67085e0b5c203552f83ae2992722c01b02ca391408c8b7b0c02030a9d2c47102c64e92a43d48721190456aa1860701e60454a0f54b583ae296aa58d0cb1ee939f6360881d1cf952a600980170079521e0ed818f0326182a8fbd1f724a151fe071860ca8e73e8c3cd546b87a65632a2cca65155a32a456045518cb619440c68550a8ab058c2389454870b0e140ed54578afe175271dcb711c7551560468844a893115455a5433a716186a422c8450811509e54b9419955a294c53253e985521f2c3ca4c9782ca325c5bd53c9943e1954110869b032e359a71cc0731c713d361528406992f3d3464b53a78dbe1e0a9d2c11703be071a9c6c091011e1c243285379952e0ce455653738caa05745e6870d1116135496c534b8b5214a2280c50114d94d063728784a66f2adc5508f7115114bf655a8a9f150e33a49a5529d8e7e33625a2cdab168a132c0455287855e3742187c33105aa0c3a118c2e50461492e8eb8654a48b0b6c4f08406a4632dec15582a1284e0222908d20b0e1a15ec03b450194d21404532520b8e220b9438651dba3b6058ca0f8a17010d476e046808f2b814696114836ea32f528c1b75195963e1ec4588501395422a7c8098a96a2c327245028a4116d543ee4e28a01147a2daa127c32d049e0a2284ed577157d41eeabd8ac886130c2420350738f4e2a6282bc87d10f609c43d38390a07b25cc2e545bd90f231442de87a7152d40de3f3870c9eeb14c4297857d0ba93bf69f48ac49d572afc5708a63152a10348394e8b9232084a734c6dd17461bfc3ce84ad241538b63b183d313e1383e57e8b0115a2259c57f4db78cb63aac32a4d1795fe4cec77e86d899d30e6c1d18a709973222c2c492d898f751d454d4c7987361ca2625caad155e1e7c5584b8d8d1a2dc45e695ac84670b8c11949e185ce11124dfc4cf0e190ca632d815d0d350c4668b837c84eb09d4188832915c22b944598cbb15d90ca618888b318f226fc1948311116a09d442d8c4b1e2227841ea8c7b171a328a625cb2527ca312a63dcb11155a4d5c8728a6498f30c4413a88b318f22b84adc8aec98f30ca418888b504ea216c1e989bf13c22f4e5838aff175f31e455549e193c2328c5e940598a7e01645d74bd3964a30dc55a4b8d9d061e9c5a9c6a9188d278644c89e115fe1e9c58249e18bb24d844f086732ba9278659288f3a6da565a44ccafd162235946564861a67648c2188c859062111e61a288c8862322ec23c89bf04ea2184050832908664b8c42d8825113235c4188879d163e2a249a08dca913300643468b71043a282a188c9bf08f20ca443080a108664b8c42d889904ea00646b88477141607dc8f58447062111e623c88ba86231aa4188447990c20284194843304ea11e40b2921d09be1fb616b8f2e88f321840508329086609d44df847910b64e943f6815d141608b41728d710cba219c6728df29133506458048259b6e2c42188c31111311fb626f840700ea01c491e921088f32184050843326e6088c5b889e109be35c42c2857b02c6194465c8e6884eb2184050832908f20fe4459827487f3)) (q (ReplayFast.packedGroup 6 0x11bc9ba4125824a31f2888d23122cd049642c889d18c62ca401c8b3b26c20d341f084ff0d0e19542198d71229a2174328816325da1e74ad982db05ca031429a82bd08024b4c237825b0e124bcc66a91110dfa07841088919123e248c470804d0ba648740928a68a43b1fc4ab382990f1144463438d710ca209442bd95869c8b00e431280191c89318e01c889d18c6135caf1911098c7227442c8c63243a22fa888c65516f60574888521d90b22c3458a8b1b0f3e1b7c01c86870caa48bc2568b290df5430623881632189318eaf18c629fc32a7c5b28ab498c7227442c88bf10b2194401c8b7b0caa057488894151b022ca49b0885d0b16557c15284ad18c64b64200888b088e1e7437d8b091616271451e8a011fb34de455692290fe20822015c1d7074a00aa6b7cc93236e146c1d68d6e824b040c0924f07aa923b9e73e87e88557478415545958b2a451a764cce314d939f6aa4800d256d3526625879f195229a22b7c56f0ad21b4a690cb170dbe2c3a642caad28a25062631c07309a64442304c6250c11174e5558c8514b108be3f88b6710660b1c89d40398072318c409889d1cfa095411787c51a423c1c3ca84458e1e213c180809e845f21641178039113a318c4588b21102639f412a8d4921d2174c2224d4990b208bc01c889d18c6204c73e82551d921a2496086851c56352493393d29d9300e444e8ee71cfb08bc44e803910b202f42708e7d1d461546a0b93d2845f227401c885918c6204c08890c1045e174c2a887c51a4240447398e2f0e1e1e542919099055a027a2e9c08f21d21a2496086851c563d5c2e9884f05aa0b7c16e8b611a12021a2a8c22f18c6430401c8813113a3b9c34492c11c563f647ab80910aaa1544045879701d2027ca21422f8072318c4098859022243047f0889d1d92023c874868925821a1471585d3045e1e52874d2330ca219542a781571c5652227f0c7c51a423c1c3878795109e027c19689fa9d933b2401c8c6321823f64a768b4e9fb3318c8608039113a22c44098ee70cba1a249608e2b1eae5134a5080389dcf48cca3381209d93216401c8c6311624304088881315b613bc7f0808d1d921f14ae2870e9d93318c4588adb0e8221640888b0f17fa3b240478039113a22c44098fd9150e08fc5074ec998c6430401c88b11026055c7158ec90f2619347734fd98cb642647ec87cb065e213a7f0c8590072318c45890c115922c1408888131fc22c3c3e28d211e0e1c3c3ca8c6125f627ea7f0c8b115b613bc3a08a11149a209c3bb888d1da22ff411a82fd1fc231842c58b4f102219744c6954100fd3f8656d8741142229344ea8a9f18ca07f4a1a832d050a0a0c02280530796233c7f08eb91569430601c889d2167204c858d3e9017942a61148f46a0e71e74860504b82c2196a81bc5c729c2054436e93351e861c941778c5f09da23c2758ced115f9318e7588c7d113a095401c86870caa48cc3288c630a9e3b360ab8b5129bd3ac601c889d017a31f4751c6870faa555a631c687245a48cca3384d926a628ca5c9c85507e122ae28987410e861f148608a768a3721748e443318f2e08be16a884e830f1cec3a08ad6812f114c5a1403990b200e404b93c3022208bc0c38331258239cc32e8b21162a36545864331913a2164328865526e25764a9485771f46360473c860b011e1684198862e830f216401c822f012e2c840c384458cba51120c3c859007208bc56380972786044444e8651088a40dc2bb8d811cf216840c380770fce213c16e8b9e830f216401c8097045e2b1c44e8655164211149e18111206e54a4305862f0ca2056c0c393ef10ba06ec897851b0f3a36aa222ca9d164255c4896422f8072216404b93c302222c8458a822f0cba4b0415b8d951ce62c3215bcb2118a22a72117c03910b2025c9e1811116422274328865502ba22ac81b93712ae257ba04bc03910b222c49e14039807222741178255012e1a1c15b85bd08891dee1978223051516f6960865d1ce60e4a222c0970d0e08bc56d8b170dca1d042778ac9160a29344ea8c250e5620145c98a0e856f1974a7c93aa8073025c343822f0cba545c4ea8a4d160a2b6c58b8a9f15921b943a084ef1a1a1cac4038038845f025c34292c10d12216422285ff0c0a08bc8f08de32a76359c1b5847108da06ec11181db00aa52b2117c097088a216434386852582197444e822f022216f4223846d056e35cc26882330ef643a4529c165192e51bc32d85a1109e0b5416f921c8ef72ad454f89d714a631e40b28a6d01f202522dec85902222274a0f885d056e35cc268823318c5111642c80970d0e1a14960865d113a08bc08885bd08de11c4236844523c21dec6b990a90e2938e61cc90d68ef74d8415e8e390a263a8c9b08ad516122abc27793ad0ef636d2751c87d1b2a21e42138ad315fa212c3d695411a1a162c40390fa9c732b6c55a8b0f09de47e46da8a870ef708d4197905504460a141e88052888b216408884448b7b2164088885d088a47846f1840101de0a8416b82d5054a014c90192d2888b482c15bc2b70b7a4d844ea8a4d15b62c5c55a8a9f161e20148bb84ef067242c46da42b7856e42cc56a8ed116110ade56d8b170a263432117c859285e025e04b8859056e0444222889d0caa194411795291f4639e46c08577011e1684305862f0ef6) (q (ReplayFast.packedGroup 6 0x22c409e8e791036206432d8c9702c60fca09ec0390182134c26b84ad10b2020c458889d0222217409e865d0d124b04302838b03762874125844707260ada125c85d10b20f6c01c84d307164b0432e84c909ae020c08888b1283e4314326824b0e12173c04585b5054a1454af683b484970f6c044824b053e0ed20ddc85d010622c40dd811b248a294a16fc85d283e046a09ec89d10ba00e406084d7095a216404188b10222194432a8d810b52058c0ae85cf037604f47b682df088e0e4c54e8a6b15664f746c94393a6c22caca13944f0e6a51b473d86ff153233541a9939885bf557ca0a82a5010600e420082e705be31f209ec625143a14c4062804f26de04f454e8ab3067255b209ed1d326fe120a060c859010604447f092c1241603047f0865d027a045642e808311620cd2060cfe12582216404181112416217401c8fe10d0a1a2432e813d0182227442c8083022222c408a808f2b9e04940418fe11162197409e889d09fa12a432d814507262e3a08ac0390c4a020c65881151e0e382a28bc13b280904f644e813d10b2020c01c81111ae6301209ec0c1113a21640418111116204f47f0868910ba0f6428b8819274a1c2228bc8590072020c088889d1fc221741ec813d0d0a0304458838b0a2d0f6604188b1007239141ec451787b64b04344865d02221c242e785250a2e03ca292c0510a5a13dc02182a5076b3aa4abd840b2b2e100422383b48a2f173c19795ed109e145c4f082db296616d209ec0c1113a216401c808302221894292868507b20e2c09e43d9992e059408a865a827b2274041803910b2044406086250a4a2174344865d116204f21c5c16308e2475a09ec62503b61c242e78533009e0e2c1ec80c5023604f21c5c9c709060e2c54f9435150e2ea455a4709802e0fca292c6510caa2dec0b18709022a00542ad80432952174473241158b9e4d2a060c859010622c444e8039022202440468fe10cba1a24960811510ba149400d80c11b6e4f5450e83350fce1c54112900c943b076c3128a1c8a4b04547f08689011a227442c80830222382c90888590072020c0888fe1011a227408a8e0b0d12059c933885d0cba22c4ae78125066b098c1c991dc824b189484d411581063f84960832b0d12197440d885900720444458863108de21741508313046a482c8b3840b00ce0cd442785b7024a0f6c08a8525051655ec5818d3714d50496312860d018a04944e3ca9d164255c44e34125824a013c297848309ca36d27f0c89d18c600e2754d5711d513b3616d884e9d532a745868cff150939de11487148a3f516428f92ed19aa4aac73b939a84970cac3b5824b042e0a0a73fce7f1b462e3c1c98c850e6a4b1473d946d10ee3aa263ec5190c15093e1e5804f049d2876a5283d9027904968e99361165655442418125071e50d47f04483a6f252aa092ca2120c62872041c0390906134c0419183024a227463e80190d0e38d476651838906020c09280390992134c63e803910b21a1caa4800d18222d4402080f110ba40c61b7836b04320f72766c0e900721a1caa4800d25960774ae58b50810731f40418ecd0072120c26981250d0e19540ad8b5127bd1b0e02791f08d831d3c541408390b222fc09286c11d9a1b0c00984e10d3a0064241803910b21a1c965885d2306368c26b8687095a2cac930879d1116020c20591ab245a1484818522d95362a54a5e8a56a3570f6c8c18b2b24c21e74445840b25760c0c8d5922f2a6945068a090989d9b31f401c8483113a134c26481250d0e1954766922ca45f3684642820d14e632a452a522d913a1a1c32a84830072134c26b84ad024a2164917815d2ab2062c445879d10ba48b4930d2c5190b321454b522f80ee3a8c0b3522d963634b458651ddabb62b228b8c067256d45365ff8b0e9e8f07f46b34f078c4a51fa241d5e30905390e04785551c15120e44e8125007221645a792330ca219542a78575245e304483682510c1e01dc0628e431ade0484043821d054e095427e885d1e8e4e4c0fd852d046a09cc8ee84830fde516499a851e9adf21640b18d6f27a5390e04684e102cd352627e852899d74f748b84bd98eca4b9a28fcac727062aca092c1250a3e33ac42e885917b2049428f8ac71566216401c8b3b27052f665ec81250a3e33ae42c803909ae134c45f95290d0e3c1a5eccc7d0072147c59d834d024a227442c86870caa48b48a6865104a257640ce80c50a6a21745ec936125da2ca4979939b19aa352467586fd0f1607f4146926104b64e4c9698e43001949863c582f903ca0b04108945b1d02201448c8a4511e133ae97993a719a9147e42c88bf10b2049428f8ac7153a22743438655028a103467594048a3f216445f803924c2135c0929529095a227442c86870caa370c32895d92402148428f8d812b6a023c0388167003221741ed933f04b24f1c64293011dfa31fca9152678b5212a46db5261abc648be01c889d0caa216491788be9c8701cc2a5808702cd318e9308e42824b0494631803909ae41b463e8687179a35c2092cc63113a049497d8c7d0072134c42c8b030d0e3044aaf8a6b10ba499c73e52fb824a318c63e885900722cec5358b03229a2174933c0c5243b00ac559412598fa318c01c812509a64784256889d0d0e35c4608955f0f3a0b9442e8e7d165a031496292f2a2cf) (ReplayFast.packedGroup 6 0x33748d88c8d17664d9c279879f0fe22d9c66c8833252e2e2419188d285bb573455f42b789e613d42ec839b217609148bb8955147e504c7ac412196362c343cf87f11492274481c8823191a001403288ed12d224cc14c81208557217455541bb85d62ca409681bb098e2b120ddd4c926c206ec5488a9913d226a454a8d1b28ea2a3454b92950e4e3d0c10491b106464a5c6cd41bba9924d840dd8ae51392281457f8b09158611cc80383b3081a0cec5158358837753249b081bb05564ecc56042ab8f3e353463f906f1046470410385d920be337487794e32b563cb44e18925021209245b3412da9924d84175846f053e2b9c50489cd16024e2c5898a9b161650cc8038ec70c3a2ecc1d98823281e0f7c07c8c5f025a29a44788a83262245dc558429fa9924d8414f8a91153227a44d48a951a3651d454b92950e4e3d0c104904f236213d466e83231daa4a5c62f810716c50a7ea64829f15ca27245028aff1612401c2ec901919ba536c27a8ec709e6317c8b0810721562d8a14fd4c926c206ec13f89c5203233745b384f509e62e2442e8aac84ff3534103879f238232344118c7f07c2176482f901919ba267c12590071386317c083892312c23d9414c87f50241092e2ec8c7f096e323472f8bb31fe657045aa85c8837727d45708ae30f3e33fc6a68c7f0fe2081c9ff412d841a04b42fa935082cf12dc25d41218f12165473840c195ce43e4566409595c2339c56840839c1e2b8201cc24b2582020c06088130d1238ac7ab957d024222c401c81bb04fe021c2218795013e342201cc24b2582020c06088130d1238ac7ab957d0cba048444e885900720444aae88b102ce09fc043948910ba1e5412c809f05aa02541ed828320190256087809484ff030442c80390106044444e81210496059c458881325821a24715827f1eae1974a26427f8b9e1554198424b81822274041881321d204845a78039053e30448db8e37002a48cc42c93d3008622c463089630066254c6498111077e09fc0eb824b24a25134897904d1fae19dc9488b691ef1092e01c829f1822030444e808302422d3c91986552aba02f40ae8d6f018a092a14fc0c1169e048444e8083102643a47e988b118c219540a281bb24a24e5c139c85d23ed06ee060889d02cf42cc04141218072020c060955d02421a240b34121913a020c060881310ba138404680392aba2164919865527aa06ec60881210c1609cc0ad818b206202220ddc1bb113a19540a280c10106217427088b110b22b1c5908ab30892145a0ddc039053e020c44e8655018248cc409885d09c2135c256808d27aa55740dd860b04e6056c0448c852b061e74962429f81821384046889d024109fe00a94a9077e338c0eb86d90b6e14b48f884ad09ae212c962879d10ee146418a849084e738ac03b832b0a3106ee96595591e5202220b3ce2b29b1030642e80c102ce1a249608685007206ec26486050496020c45884d70cba0cd444e80c102ce1a249608685007206ec26486050496216404188b1022209cc73c881b1032196c5168cbf0b7a3cc2139c0c102ce4b0401c81bb0c0a2164041811104e6173c8b8924d109d09ce44e80c102ce1a249608685007206ec26486050496216404181111b6e09cc04681610366021c65f821d292e4ba41b74273899209fc302868525821a240ed8cb1221245c4195851d109d092e01c885923c221746b3953b21820dac111821d02ca076c1ee803d007e44220ddc16725821a240608859010604440dd87e71ced06ee42e8083116206ec01c80c11676059c32e8334837700e40608b3b02ce1a14960865d113a216404181111162478442e90c122ce0f6413981bb1032092a139cd731ced092e8f091670cba06ec2e7824b1ace45c416e884e8497197406286010a66014482a832f0732213c3ce8879255506ee155801718c2212c6ca899682cf030444e88590072020c08886510caa30440dd824b2a52182c29095291b02023c01c84d309ae020c42c885d02ce0f741b58e3f1b51059e6c08091011e059c0ad93ef043235aa0b3c07702ce088c19780192405092e42c80c10072227432881bb1b0216a404185cf09a60444a0a955f10ba478410e836f06d24b4c301853104e655320ddc0c10072304444e86550ca221640418111116241b430780c50376206c40c8d6f049506ee060860f018a00e4836889d0ca2304442c8083022222c40dd824b90ba484428f41bb818241b444e865110b2020c0889211113a217406083e10c1e031401c906d04a230443288535069a2164041811111624d840dd85cf271a151c2d4808b0a5a01dc8f081e1043a0a9402882bd20aa0cbc174825b07321e741258b03243a29aa125d2ab19aa4bcc913878b0e6a201c14c921b174a24ba0ddc85d0caa058c30780c500723044125846f0375092e42e865502c6183c062803904a2304432880830376444409e91e100a2174488a852c837746dc649802b239104f69189111065a483c75391e0822b013c88440c1827a00e406084d70376197408a81bb018217fc344865d027a54a401c84c909ae227442c8083022222c442e95cf009e092c04785cf143a436c298424b9b6e09fc50e81b3221106ee0dd885d10b200e444e80c10caa051409e84d7095a020c4588e7e837700e4060813d2a52480209ec0390182132426b889d0106))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a5c1c58a8a866b2cfc7a88c652b4e4fdc5568f63048a36b20ddc5d920be532430d85950a4104b659585d920be2f5c51c8abf15fa2a5455585250dba3d4422487250d0220acad140598072020c9b0833526c200e402485d901060284594905f05d618c45d9805914822bfc5618b091d8e356c09681bb0d562cfc42e8bd71c8e2abc1c5c449167506ee1a68a410bb2417c5eb82eb23620ed41c5412d8bb22ca49b08bb320be2f5c1758ba70375016602485d90072020c0508b2926c218c45d9905f17ae0bac68787f116ce419c0968b8f069a0164355807f11ae247c49489690c262b04293879f252e372c117824880b31fc48338d0f09e62d9c9b08bd70bb2187442e8b5518962ab437d8c8d00b12e3e59487f120ce32942ec93611766417c5eb82eb03761aac46b8b3f12d2184c56095a7151904b601c80a1157e048642e852481070124175889d0c6213840418b03162a2ea454e812d1636292450689d10bb22ca458681210d561a9c5c7412187c21764090861a975310cc5e24121965256ac09045c3830e1cec3a18b8d1505020e041889d025b226c09643378d56235c59f895f2826335c36594e11e590c2e2e18e4c825b11bc2708091192e2f144448437110e10d4918955f25461c4c04481f51bda086c19b4083809211bc27085d900720bac3188b2926c22f5c82f812d0fde0c2c8f5808317662e9c42e8312974f17645208aff16262c2454c86ab171f569c59f431396564d845eb85d920be1c9c1048c250e4a2ecc18986ab174e29145588b0b153623d45258b8e974f1aac59585d920be2f5c833807f167e23d448f8ba7155a569c5454ba7a0ce186410485d920be2f5c9db8de11496131415b8a96898b3534ad393f704210c4e9b08b0104962bf2096c5d920be2f5c270936108de0bac048889d007218c442e8c97178a102c4448433086e10d432a923116564a8c0a28f8d011207840418bb3025a1aac262831315622c2c54d8339171f401c91044c5955e2e9c54c431385d6343c5b38619147e08d42628313062a4a52096caab174e2a52041c2eb010613fc0964049916200e45d4889d04aa2b845c786a715d2012464280391576506c519885d152207f4553840d16c9321601c8ae715d22cbc55d89f5146226e457287f12b36233e1048eb88c271fc468782090c2631dc42b82972739012601c8ae9165e2ea455d889d04aa2b845c786a714620bac4fa86ab11ea23744dc809115c62e9440f885d154e56eca4583a713ee32a475c8ecb0092124c46784fd159a013c7818c7d8aea4c7a5d4c2eb00722ba444e84e1271222c45978ba917492f16888916716e12ea601c84e115ca22c457387f1184e2b34393803910ba26445c6c765171a4dca5d2cae515ce1fc45748b2f15c227d45188ae3065635343cf906f040e4ffc9624b8f971e00e457482eb116221743264b8f80722ba44588b2f15ce138457287f1209e22c45738a3113722ba45b3959b16ab13cc27a80971712187259dc5d91d8e294e89b8a2a943b1a9c35585d9074e2f5c82f9137139623ac59f88f11226053c50e83411d660fb46548a2d18bd0fb62078489057e0fb2516c8eb1206018c33885f91f2203640f18c649457272c76a8b69081e122250ecac515821d1c7638f8f16d24fdc3da86fc93d3103c5b442058072081483b49e1868615bc76b4205802a004c021896312a600cc2ec803d0bf2463466e8ce720323ee48d886d32a8212b4810856f132a13d42db852d0e62044400f82051dae130ca958f0e840b042427a84f302162d0c39d85d90dba3b1c10287fd2505271e2ec8ce318a217e46bd918d10fa3ee436980d90ad2109476f48e5806e23921dad01909e6176439d8bb319ba08141da49898bb2215c374901927c63372490c8c913111c263bb8847104e0bac4699019007613d42798bd729921c22469cabf13de28a45649501203213d4277918d2a821b4c46b856f2079211e5758abb154e104ca4583a7068249b47f283ef07e23acc0f58fa512611c2675c8705aba22ad2326cae7165e147c55d459589ea13cc75c85948b7b1f343828a328b2b33746d18b2b151610345c183591eaa3ee4472452580762aac27a84f31d7114869aa89b11546186c30e8109021628fc374834322b9147e4fa8a3113722a9ca4583a706823acc1bf82450212042c51f904f0c361fec2f28eb88a3b2c545908ae91606482458d4517908e2b12241c4131af644bc3d787ad18be145c42b861b06920d1c2414517921a21542f388c3052e53aa263d4c9098e2bf41c8925b231a21f4aa0856f084a43ea28aca3115ca4e245758ae3098f1cd41c743f3937228c44fa8ae115ca4e245488aeb08460ecc43d87af0f5a35ec46a88ed18be240c49d83f310ae186c19f833d090713cc5b143f390aa179c461835706b207fc06d81d7234d0f6e3a08ad087b32b945718c9915d50ed666d810b02122cfc47f895701b217ec2b784c2872713cc3f885d920be2f5c42b8349068e2d8c51f88fd12aa040406c94130bf5025e2f38855074e025c74e438b90ba2aba102c4f302160424a8e8a3f0f6a081437e4335958a0cc642e884680b3417c196885706920d1c005896900b23a02196caa31766575a195cae115ca2b9c571879f1a9a31fc3f88b6723663364419929712be0c8c4904083a9924d84041929f1d262f1406085d92032) (ReplayFast.packedGroup 6 0x1a2c32a4a118bb247244258fd3065a208c3f8900714212e964138b29154e2b8c5d287f11883091c941405980b22b825e2c1fd04cd2ea64788b63021226da5d3c6a720310cd61a084490bb2387c7cc8334971f0d0488d4b3d9a9a319c3a3879f238232344e585d9226e28445b487f71f322cfa52ecabf20d62aaa508c79f2b82464c41949f195861124557481b807600dc8a84749a8a22ab2360c5c703ae297228ec7a30f4a2522270c2990f15120e8c88369018a0f440158a5e8883110458d86c11615110672e907f150904860908b1b16161d3456b412182421d2456c404990b201221c9c9b914622bac55d8ae5154e104c1a083a724da21ec3d687af07e23e741bf42eb888215d463e90cd0a510b2e55f8449155504863a395e08093227401c804902422c0c0508ae916421384237851d02220b2c30b8c5c85972c8458a92a71619048601c8049113a18c409082550596120c1c9881b10ba2844509867317a20baa469c04f13e10bae42e882705d626c44f78a291546234c35386ab11ea46342568b3d20222b0a59ed18d0ce61764372838f223a3bca509c5d9157e2aac1a084491de6284c57f4a118bb20bac52689d514222c145648ab506820e9c2248ca91b5a0dfc1969137048a042451f90190d4e23c44758a2d1226317c1f6cfcd07d9294e55f9003155528861d583a1075a2a1c54f8a1da9a629b2384c6a70e761b9c37488c502124f3c8a8871d066d1afe58b86e528c9120e4dc8a3113ea2b845758abb10ba522c5538413074e471c42386e509050b2e090803900920bac446863105961afc413885d013a1ddc3848a1d0d031a0439a8ac115fa2ab420983a70892471a340c5d90d0219cca15918d096e12fc25e8673198e176482f86ab0d4e2f5c5e890df14522a8c84588d711ea0e9c06689690107292c0418f1e943b29344ea8a11160a2b245878ab50d4e1aac39a8b3d119d1afe16585d9024200e4024885d29221a0460b86dd2286145a340cabf098f2bf455583298dba321a165c121007201243188ae115d62aec1c9885d05962a9ca4584130e1204f61d391c6824300e40248091113a138423781210726044409e84c70c2e1c346c085830651185e3f387d902ba492a263c0910caa19440ae8d81242104f642e882709c20bac01c9361027a1d0439a8b0f147a2bf44e28a0107222ab41c7c9c722ba1a9c355834506862cfc462887d24b612cc212908a827b13849b088270bb20bac01c945b176604f45208aff1e8a09c458b8b09097a12fcaa090df11ae45844b981d52a0504f62ec84e126c22ecc23782eb007218c409e84c724b60e3c33992a70d5621f443c84250f5a43ea1c7ca39071e2bf209ec5d91766516c5eb846f113a206c04682df10ba209ca0f84e105d629345828ab5161e0cb464688d7167e23c44b985270b2a2a7c309865d1e5a19442cc813d150d184e5878c8d149a2f5c2ec85f7198e12f406292ff0b961b6c0e481d503ae317c5368599150e0f446f84595991a208c8038b688a4f2f5c89a8c5f05a20b3437e44738e762c021c9c049117d0e2e19b8b5480b3016458041218092227423784e100720bac3188ae115d64e2428a81210222217412587410e862b3453c8a1f24960574156cb9f044a01da125caa7146226e41258a91055a215c1a18345065a0cc651f861f06f21caa196c6ab22890ab655383a7146226e42f286171322025ca6984f51d42297a125c423168e34945b2412195ca28c44dc8ae7165e1e843f88d3928223a044198831041219dc33c82c90b1a330204ec2cb1a425192024c8b10091020e35586dd0bb21864084872b07162d0a02cd36115fa2bfc4b3824a80932274041825500b202740248ac516261b9401c8330813b0234048881f0f9a38bca509307055a50e2024c0390092020c0508059013a1bbc44e825505d60484181832d03fa11cc113885d2a450cb60248091113a1c442568d811bfe335a181c5d920be2f5c39d86e50fe2309c9708d0f1766082483383370c3a46c41c94121807201242ec80a120be2f5c39d86ef05d628a49968ac309fe1b943f88bb304120cdc30e885d0659027601c80a1113a095455f809d283628cc7868a94813b00e40508b010e762afc51c89c115fe04846874059809200e404180a10bb20bac446863116522f5c82f885d037601645228ac515620e9c1a08dad0a4a2d5430d40598c62223417580390092020c0508b2910ba06ec02c809d0132026c8338a25145220e436d83a708924c8a02cc63105d600e40248083113a09540508b2900b2207c42e888d037621d43bb812d0bb2417c5eb809106061aac35388d711ea25a42908525155a356c552813780723c0c2ba84410aae153c27e800d18fa14a43168131026e0daa292c6a708923ae40038a1c8a432f5c2ec8ac115461b7476391ef233a0ed61a18a4b147e0e2e25b93f8860718c444682eb00720124050889d10ba06ec2ec905f17ae095430e861b2362148427284f309ea3ae455694d70dba3b1c1818b3f1daa2da43da86fb13e620e42568a730b6e433a181c1cf2a82040408386d90cba29642db8e6903fa12ec53983d1009e3104181433597ae294c59f41bb8bb2417c5eb8a39157e2bf429286dd0c3645445d986be825b2f5c09681bb066a02645108a2518d228a219ac6a70d562cac6d185d920be2f5c59f91ef066a)) (q (ReplayFast.packedGroup 6 0x59c339832d231a17e41da8a411612314476390df097a416404183f3a26e120a041c3a7231a12dc33990df0bb23b1c52085f9065a11447e5916111ea24fc0668082876b19cc7798c1f254e21f48ce925b068628f42128f9082cf059c57f42df874e206c5eb93610bb20f8444e8a4d160a2c5c587822f065a1cd46468c1f167e23c42ca8527153e0ed416f8447226e12249d782c70f561bf216fc08f12d62c3c39a8b17149a0b7c309865d1e5a195432882bd02ba3faa1dac049113a3184a2a8163003a36da125c111007222745708aeb154e0e9c1da824b0e861d0453c8acd0a2a145c223851d0cba2dec434821b07e62a44a698a1f14be359c062802a87e72bac570834d0846471c1f9451d8072314443c90731521145ea0f861716891456024889d0072302483b945502c6431420193c91c761952125c039271200e45728aeb154e307c1258ae0876b00e45758ae50c622b8c28a83d91b2a1cd46048183076913165738a45141227345808b1315622c7465386e5074e271c8ae86a70d560d141a1941124b621e42128f8306071eb4474824708a2201c18144838bb23b1c86f84b711aa23a44818a4b06fe2de408480d882cf28e45828aab15fa496c3d38d951932486c36f8c8d1ce22d1c49e919d02cd0ed62c5803915ca2bac4fa8a31137218c457183d90f4e365436f8e71084a197433b8b7b10d22da40328c5f03c225a44619147065a2e5483c878a871708247a4929b24510cc602c8e268657270451c8a531609016642e8058862344f47c042b7809e4c0203ec2d70569016602c807d11622c6a03ec03900b202845598049113a01f415b839927ba0e941d18a9d14d62a1421993c101c20da4111821916e221a215bc89d0092016401c80a100fa2acc58a858b0072028415b8a9d0866209c01c8ae90bb22c0c19683110e7e2ca4542822723220da406283d1005629aa189c22707a20da2188ca9d00722ba45818a4913a20c445868313088e1fc4195834517490cae3f882091d390c4e01c832b15d10c463f886e5141a1e7c37e81fd23220314663867514210ade01c831315d101f662e93d280b3016403e88b1162501f602c807d0dca00e44588516853f2afc372906a80fb016403e88b1156101f602c807d04fe0a7c45882b686071cbc4be837c856f22742e18b28853f307c45885d9065a2f5c3728a4527ea0d141a1833084ff22c4580407d807222c457340598072016457289c9140a290457f8aaf1c8e176439d832d045e01f456183410892233c6548eb31d72387c89b8335000e28b2117c4f5174d01f601c8ae50e762bfc318807d1bc20824117824708a20c42117c5d9065a290450289c9167e23d449f88c5149608bc8ce89890dde1c2203ecaff00722b942ec832d0e76290450289c9104e18c43fe8b3f11ea23fc49f807d1a3608bc195844707161c8c38f8f090c3d08be2ec8a41140a27249b08b0910ae467476383b480fb1cec2ec83392b4e4574384898880b300e4318805900fa1cec2ec881b17ae09fc3f886e504122ecc1178aa310ae0d241a388c912ca3fcc63b8295060508be3f890670bb21b945d9820916ce309c5eb832d048e2e2459f8cdd12360cdc3cf8d4d2b4e08ba13fc6e514b901f641389b9146227d45708abb154e2cbc3f888cf00fa1a9c28f40c186461e9441940598e76030401c805904fe206c2198b33007230c413f82b70bb21bbc1a683e110ea22343f886e51a1a08245d99067053e253c89b848300f253dc28e8a10890744dc83383370906073c59e44839ff6123c19193ae871744dc2ec832d06fa0e0c1a28a4b020603642fc85fb0cba19c481092231daa1b2c41c432b97b605745e68d710cba41144c042b78bb210cc4138a391556397c9f894cf0dca08245d9919d044e2d0c8c88369018a0f444cc8a6284ff10cc5708aa716ce2644113848280b303041a6882700720cac40d8039069a209c1959361086609fc2c58059074e2cb46259293155901665eb8631104e01649b0834d184e1fc45b3829f18962ab45ab9567253a20cc94b832322a90a7e3f8906716ce082468785d9065a4edc6f0824716aa2cfc14f833684ff00e45eb85d90c62209c02c936110ea012444e8c5d0fe2343c5b38bb32392212c8338b55074e33cc6f0824704fe3f2c14fc91b0989030639d8b2b113a0a7c060896710362f5c37783e10092223415b858b0fe2419c5c68c7d1516309c687820916ce091c1c54c7da26e419c2c58bd70dca082463e8a110f461e9476a951d09b63d8263ed1370b162f5c2ec80790d56073caa08cdd1ff6123c32e810706462deca3b81e110d12e368338bd70bb2253c1968b8d0cea331c0668ba584122d0c5b3494fa0ce309c1048b6705f60cdc66e81ad129d2e368338bd70bb20cb42288b3d967e28443d18ee49423419c5eb8833106244e476a42b797ae176462e91c9002a004c00b8fd312c6034461387f10dca343c1048b671766091c15b496795562a54189c6e52a1103064138039154e2cbc9db80c1171a29e214fc039104e2ca45d280391656206c318882700b230c443a8049113a28442c58b3d0fe2419c14f8aad26f22a5c6138d0f04122d9c22882b797120ada14fc8270f3e259c419831d06260a7a59ed36113963f6413fc9cb226e0f846a68967191a2cf463380790d5609fc9d74a11942231760b184712496) (ReplayFast.packedGroup 6 0x2e7a09ec7ad0f5e23a209bc017002600544cb412d8e763342066d05b1b1902862ec83a1258e401c763822f065a2daa01cc8590071019e8d48a0a80931f6c42740398072019c02480a080b3570c2fb404980ce0164024889d019a20742aa8fbf0f36390c00c82b2819b21740664111a09250ec20e40cd80b2044406680670072227412a86310eee04b409b89af0656284c4098b00826f2c145648ab5144204da088c85d0c62223401c804900b21ddc03380cd022104d63fe8c40822304b409a812d022204dc1d38704826f17645eb8705103608bc1968341089236b44e5913706fe091c1228b3f0212243c1f68f82826b2aac57e87350269044655f89b113de28a4564950115464944560819d0e6a1b7466b84bf21be08bc8c5811108a22cfc4788b690a4e46c48af8680825b2b84575884715762a9ca458413027904462ec8abf136227bc5148ac92a022a8c56083a70bf20fcc8c640cd80b2033440e889d0aaa3c0a087c1fd1aa9033642e8059113a22c403380390092043c3f78255025a1f3451988fb0e1a027c25690cb099613543cc80cd033a54645538b2f1bc20442096c059113a22c40878b29009200e4033812d103609543f78777111a18c409b8aab144a2ac455191c9155a08bc7689283033a1b7455282350e4a13940b0844b2ace54ac177823d14e606ec1cc82b725d906eead187b50bb23b1c36e8209045e2f5c59d913709b65474a618f93198d058644e80590bb205845558aad1d8e06745588a2517ae206c59f88f511e22ef42938205077a06ea102c03914e6092417581e12096021a0ddc3251b9612443da81d516d105869198a070cba2e2a09bcbd7026a04dc2ec832d074e081209bc5d9065a28a4560822f04124a0c0b08b43068a48a2096c0390fde26e451889f515762a9c57186dd0e4a13d4467410f913e016444e88b110ea019c01c80490c623c0c12a855709fa03340ce810f03c20444ae48b2903762aac5588aa3155a356c552813705d604b4545844b2a5906ee318888d0072019c02c889d11623c0c12a855709fa0124066819d021e078408895c91652206c09a8777074e06ec102c2050892272a102c3a7045e2f5c0b08eb3119e091c3918525203106ee4588b291e06155c27e825500722b145608d5b157204dc1758e4b22b105862248451167e23d449f8520826b2afc16581bb06820e9c6e641118a6a26e45188ae115762a9c1d3844906823acc765837f048e04243268a3f0d4e18546a386e7094612b47778ae305d612c4566410f833a095412c80871c6a029c0b0865d0d1a2224952809f01262cb461881110bb2331c66b80c501860dbc07c810f1b4645444db926b1d5612541c08fe91685044655d8aa7089256ec765810f05060a1409a81c6819b47dc8e4925120ee004c00a8c930682176400f89530066258c1d3873b226e32a46d6837f045e0cb41238109119e28b419a406780b2012444e803900ce0a4c066855080cf217403340cd903a15545a6865b0d2e05744d3406780b2227403388a9019a1554a14879a819b019c238803905be012402c8c612392004c00b8015192655bc45f847118c200e4604918d095a0e9c22391370bb217e40098015002e258c01989530222462c241901122f9019e02c80cd103a35dc5a78067108650f2066c2df113a507c02c91db0072012483b8c612392005c00a8c9312a600ccab78963040a0cc43f78813003e0c0c377873b1bc208246638cd7074e493c19b9137019a173473043378e7608247a486a70d5639341c58451066d0cc68ed8c611ba20aa48bc899310861a6a181c03920ee31848a1917c85bf227402c8293a842092e44f8e2883eb07d412c416791d2317c4648ba90212428a04ecb631192317c4888293082a01ae0a783f480b301ac02c8b0316422c5401c8ae90ce6335c43c9209095a1e74ab88b1b02221c32041c3c5256501ae42e803900b218c419884c50222020c35f806b02ce027412586be853f089c38a424b84964f6c5e88aa2849726bc14f41679576522c1c940838072016419884c50222092c0418167156a26bc55541678072016419884c50222092c0418039098a059c4d785d9113a00e457f896705be0c0c32e8b7b271a21a41108b9d0e22287c25690691acd0c0e61f8cd685bf012444e8039192651540b1801d04424f245ce4167874e206c37783e1113a18c45268b05162e059c16f87430e822a1c56d8517088e0e3c32e8b7b10d207841818247236a0e0c54f810314390c0e37783a7103629345828741071e1d0c54386e50bb20cb41178bd7167e0c0c496893f1e5a4aac2fd9147244a0ed4a698787153e1c648da438f8dca0e9c5eb85d90bf2335c1818247100e1cbc1c1837d09e6186408489e086070e9c89b85d9065a08bc59f88ff06050b7e37283a70bb22c14196822f149a206c5eb83e1113a18c460f8b3f125a24fc16f8447071e331c2fd865d1e5a451c5bd8869244a07843c583b597420b0c244438f874e44dc11785d9065a307c59f88ff0dca0c0e5eb85d922ba46741a18339147e4d1216fc6170e1a12b42fb865d1e5a0af4aaf416780922274630945502c611c420484030caa07dc0cc8b9e8107020c55a8aab155e4a9c5564083a6c200e431883a717ae206c16f80830e821cd45848afd147a0e4443e838f24b621e4212830281070e9c5eb85d91766))) (q (q (ReplayFast.packedGroup 6 0x317c474890d11e2429c6fd849714952d16485930b00721ac451b4b3d87c2294c9e983a712164c2c01c8a370bb617e40628b3d12164c2c01c8a370bb6294c9e983a70bf205fc1398041002e0054009896312a600cc59686b104812cf62058041083e0b247e9848f16774f048db84b383ae324a120c5db0bee12cc2b18645214e02ac0d58911121e232459f8a4b04820df2596c5f902fe17dc4b189530066252462f80d1236a3d8442b81ef09362d8a139c90b261600e451b85db002e0054009896312a600cc28585f724b62f4443c887d0a360b442b88c5f11d224344b090a7092e165c52585410efa215a020c44712164c2c01c8017002a004c59689d7167a09cc7e98017002a004c59d8bdb008205a40c68d70967b242c985851b08a2114c485930b0a36005c00a801301a2294c9e983b3007228dc2f1896312a600cc42b86e70dd22ec459f88c5021256fa596c90b261609cc485930b088e146c228845316592cee00a80131fa621140b48071086237aa596ca5327a6242c985851b074e00e451b85e3002a005c009896312a600cc5d888f1165a102c21284270806317c0a2866d0c8a159c43c4b2d8026005400b890b261600e451b8b2d1fa6258c4a9887d10f619bc336879d18be411c3de82051852212a596c96312a631440688423168e19bc3368357059e317a524c5e30d663af430d849d0a81278e1d98ff49217324c4468b2d291e32b44858017002a004c4b180331a960204619889513c6111c22c8457072e0f2c67691b719763e5c3fc81d7026e23c47fd86d91c5225ac2e5942114912cb6656888f17c1242e529890a9657294c39d93d294bb2ec439d85e318a613bc6a286b51425294e51e8c92949b0524ad74a3d94a600e451b8a4d132a00540098017147a010c01e88af18c229747ba876117f2379a52eca530072005c00a8013146e1a7c52689950c52188c8db89e721ca2972529c0150026005c51e8a53003d297642d89e2949b00540098017147a007c5268a53a3fa4c2a526c039149300bc51b4a45a9aa21448694a3d91664c2c42d91c9186e324a51ac6b3186528c63598cf6839b154404580870112135c64981cd146201cc03a87e1098a1c4c3b2876100ae27941158a371ae21a7c4bd948f13ee01b2518c1cd0116021c04484d7003e324c0218963007a254c2ea8fb70a5a188c31287310eca46dc02b89e5146e156467e908f176213cc07e810114762d9c09b87cd0e2632e490a41cd8116021c04484d7003e324c4b18953006619743438dc10d1e28dc15e920b0fc63edc34f87310ec21c4c31293d303fa08a48db8fd30daa074c36981cd0b8a105467e901f18be13cca958b62945b005c009801513c628dc6a5808117ba224422387ef072e28743fc82050f8a1e4c852855920221c4c039875f02d208ac1b08402945328dc2f1930b0d460f843bb8013002a005c4b180331aa228a43308bdf17ba1d4467e82ff035a2cfc49f86dd09e6215c2a080b31d7928a69858c93146e35445e582ff0d46004c00a801712c600cc7ad86d503462cfc48787510bc63b3c3204a2591620812510c07105524a9250ec7d1234521362f28eea83eb189c02783d7290e023c04691f1109a30740fa828a942704245c4872d0e561ff479a4a0b95da19cc5924a0981a617e24f7c40b1fb927a607891ca93c3160c1b791a90c0a1a524e5c53b100a1e0a28eca350072294228bc5db1fba21e42fb82d102fe15c462f88d500ca240c4af89851396278406c83510a2e147442b49e1800e02b488f84c29397176c2fb8571097a12bc3df851701b202b405588570efa4bd228bc5f70ae23d8428b8b62938f001c05592f52112269e2cb8540932f1aa434f8ab700722aa24c9c1d502ea12424c4cd5d156d26062c18698927b2adc5658341127925f6038869892cf10444f442eb95f6178c175494f9556298c6548abe913b227455a493d8f0e2adc5378e5b16f1233e74d8b2491434f6c55a489d964a4db461948698bb22b82423d4fb00721afa421d1ed1569206e2038401037a45fa3c3cf7b1e465272397ceb3204a0e0a38cce8316491c265788af90f4e2bca382caa71bca0e0a365c45515511afe2ec8dd68d373c8c759469782a6500a340c23f09da1fec39641dba18a320420141b3832206cc0ed464da5b2100a30bd05500ed184e313947e8b871ecc93d4595845201da2a8c7d72665149e27484ed1681074e33281d28a4b2e8c4199297058e0974a604521960233dc583451f99ea2be4582865f15d5147688586eb0f7d145e855833d1dc21efa28ac4d30c21136e64185fa8387070c67644c580ee2f346e940578072015a20ec5d9083a17e2241c65f00df1a7c037441d99ea197c57c428784320934143441587720cfc6c143f3a436081c41186df1b2a326491a834f0856215c4748f1d1f8501be66b8cfd0da612b403743ed815a05fc5ae43b58ec20e8631192068727362455b414381e20f5431392bf02850e3e56e8ab71512551442894d487173ad467843378bb62bea19ac27507a60f5c57d8b07154229bc98b8aec866321541a283430c3e0cb451f432b917a075c55b8103074a09d43118dc3018a048a181c36b23c603c4172807685d73ad466d42df88463c1215bc8a11146071a159c1a303420dfa149caed25422c4212ac3a514d5081600b935c837715c4a8a4161844a) (ReplayFast.packedGroup 6 0x166c396401f807228dc2f18017002a004c52993d300da262c36e801f18c2215c446804113ca254c01980432a4a3f245f1851b0dba1d0c1d5823f19e60d141a1899d17fa167424a89211021010e00b80150026294c9e9806d13161b7401c8a37003e318442b804113ca266c3a1896312a600cc1008043035e279a021c6690a1608e42fb84b70df20fb4440401f802e0054009806d13161b7400f8fd301a2215a00fc04113ca007c3ce9275026e289401ec7f12539007e00f885d14a601044f28013002e00548e489f712f610cc8c88d7125a6031432e85f913cd007e00b8015002601b44c5804113ca294c9e986dd00721d0c021803d03fa48f41168fc90dfa01d425685591162007c3b8879f1926175409b852d0f2e26543f7826080db00e451b804113ca294c9e98743002e0054009808113ce176c0e489d700da146c1d5823f1926197c2fc80c503de46440fe8267064a28920f7c015002e004c04089e7007228dc2ed80411926197c2fb84ad0392275c7e980d11de604dc3e681cd0e26156403a822a839b1f3480441c9802a005c009808113ce00e451b86692aea005400b80130102279c01c8a3714a64f4c02089e50e863f74285817f0cd221e4168895312c6176c2fb857111da260c62f8961121a23a44ac86ef00660f8428d90a7092e292c2618ef30f7e1a042a04081810231840d7c51b06e6010452981af0816072421181fd25a63f4a0e4c4270082279411f8a5327a60eac3a18c07007228dc00b80150026258c4a9803304ce09a4192831908fa121ca1f88531926393c679872b1bce1b6c2ce928f0a0a422a0d7c039002e00540098e4f10f901b600b8015002601b400b8013002a25ec52993d3007228dc02089e512c6254c01983ab047e3acc22d845d06822ec479c8cf8834b08fc1d587430e4e214c1c0837d035a1b9c39690350b9a040c0848a3f16c641743f24081802e004c00a81cd132a00e451b802f19250106485930b0a36020452993d3008246d412282471432242c9858017002a004c01c8a3712c6254c8bb8109147e33f46494081802a005c00981a513ce0204425890b261600e451b8fd3044e06bc8e48d8f236e178c0818d4517de26520d7c90b10ba4c2a040c90b2616294c9e98017002a004c36e8081074e01b2040c90b261600e451b8015002e004c0408c6114a64f4c0d785e312a621ec212804124da258c43c866d11d2247428d825b10ae1cd44f641af8082294c9e9808118c2242c9858039146e49b40098015002e06bc12d896312a600cc3dd92250f4e1ec44748c5f16d224dc39a86dd039221dc28d81ef0686514a0f7c6dd130e24741088f1d0dfe215c1a28b63092a125c39587250c7e091c2cf88108393122419388df05e61c9a0d7c96312a600cc1d980d116b231442118b4724da19b41ab91bb11d204561038f1d10ad020652993d30dde005400b80130082242c9858039146e258c01e8953010206bc0f78241069a04544458c9304620724140869f19fa09cc8db83cb23922d548da427392164c2c01c8a3722ca146a0e4c2e106650456485930b002e0054009824101a2294c9e983b3069a06bc3778041007a020420592bb1e4a0d642458285018a04548db8e3d192504560e48017002a004c52981a513ce352c08a876e848300540098017034a279c01e8d4b1fa609042058273236e0f440778385027109ce52993d300820efc259848a848306bc7e98241066607bc52993d3002a004c00b801f12164c2c59581a513ce1bbc020803904b6258c01e89530102222c3ce9275192604dc71284770fd2353496e855f03fa25ec6c7828127ce46dc1cc91c903ae319c759848b252e1044a60424183de0054009801712164c2c0d289e7007201d40388223087255240b48d8f27ce49d4861956083df0054009801712164c2c0d289e7007228dc6e08c9303de3f4c11184391b1e4f9c8db9165239107be00a8017002606944f38dc114a64f4c0208889110a07bc84b897a83df242c9858017002a004c01c81a513ce1a440b48dc1113e43120d7c90b11624c2a0d2c90b261600e451b81a50cbe324a0d2c90b2616005c00a801300da005c0098015035e25ec1a0890b261600e451b8a5327a60e9c0d285db0082258c4a9803310ae17dca2686410c7e126c75985350ac607bc36e86e50296212c09b82bd0f9a49520d7ca5327a60e9c0d2890b261600e451b85db04b6005c00a801312a600cc1f081af01a20d141a185f9018a17dc12086410c7e262c0b98497097a292c4668b631222240c46c814d01b201340e581a7024d06be00b81af1fa60694485930b007228dc2ed8015002617e40628241131609cc4eb84332782336c8db42738bb6447a120cfd3044e4644ac8836e835f06bc6288c60835f21d4485930b07c2294c9e983a7034a00e451b85db0082005c00a801312c6254c0198f4f0bee215c31f849b0dd21b745ac8563165a56da0d2c90b2616005c00a801300da005400b801312164c2c01c8a370bb6294c9e9804112c6254c1d385f90bee06944bd8c9b06823acc0d780a910ae126c5a186a11925069652993d3074e242c9858039146e176c2fc80c5002a005c009827313ae01041f08b3d091612240bc81a50482319c6858fd308662cea120c90b261600e451b85db14a64f4c2fb83a70082005c00a801312c6254c0198b450482)) (q (ReplayFast.packedGroup 6 0x2c0219ac33515d9294e29d92d49497178c5544a2d8bc62bea514cc5314ed28962278abc8187030c043411395960cec550403f822600fa19bc33715d9287e2199191080e02fc0c4801e93cf1d7450f49e58dd2215c0f6872a93c3112c226840f260516f63e68fed0b7a25ea4ebcec10d52265601c8aa092a703ac7e844c58ec21f8c262843b12a5262e0e28cec931303ac1e3836a92f72784445496380721a52072c0e5010d1f8e3f195b08b6716cc67645958b2a0da24a9c3d525f125363e28ef88fdb253413a92d90ab23fdc2d687ed276925363cc921513f64b643f68ff6898b1d8426249218e1a1c3c90a89fb214a16b43ca40dd824e04a405480dc882b205440b8012879703541dc87b5082a17ec60788550795105606a83b9005a1be420a835f030643aa485c7330ff6556c4184093811e024a46cca93241a2a4225ac8c5096a2da2439c7950b5a1e622bdc7950f3615ec2ac48718c36187c34f8e5290df11a48c447eb81da0664305413f8c4e0f54077813e89fb075c75a86d487172bb413a838b066b197c57d432b805e2bea021c76d00862bb442d8623116a219c195804f290e023c43994b10c0d0cae45a885b156e2c1c537832b05d5010e2f683350bda09d42f6884700863ad427e4043916a1fac576885b0c46010c4448beb00191fae2f687eb04ea3ad23f5cb070bda019c565827515f6197c3f5884b99c629ba3f5c5d9009e216c7168ab706522c4227ec5ed04ea1fac45a8d2f0c52013c3b693911bd2006c644808f09fa3dd23f5cafb160e197c2f687ea8a4b1ccca6d87b50a491fb613a8693115e22d4033865d1d6a1afc42593d710de1fb45708ce314bd1fb63f6912318b61fe4534486f94ae338c54a484b84ea1a4c45788b500ce212c5498aa11f2a448a425c85b10e209d43498889115e22d432e886f11b21ddc35f8eb51216212c6788ab092172b3c552927315b906f62038401037a11ea46cc3d70eda013c3148873011e024423d908d22b6100a439d45723e121c642d82750d2622bc4388ae115be2a9c9398aec90e309d434988af116a21bc4388ab113122aa2438c2750d2622bc4378871186e2bea438c3e104ea197434988af0d7e21bc75a95ab1ec2335c19c8857211218fc24d85638ac65504369814d0b1a2532437ceb52455212e19c8ef315e649cc58c47ed9526316c53047eb95f6176c9eb47e588e211bc009477d8d1209d2073c0e7010d1b2615884068d03203c23088928c231b9c78945cd89ae2f62297c70f0e1a08a426c80768117022c57845218d4639ba28dcad10d462b72259d1c11389022e3a38af481132bc45798d4d15e9021e043808b0112004a13cc073001a09e222ec29326bd055e0ab865888b719a457643cb8306544a1e4cae90cd22bda1c2cae30e8e2b9a199cab129262a0a183c7d718510b869608c108513081c002802d06ae05fc7de4273878a56346e08d7084c31d94a6942518efa18fa120d2c127c108c63b28c04840b2a041e68aae839320ac2484081ab8e2b9a021c043010203c4102807521b217540e4905500a2218c8f841c9810203c410280750baa475443591f080870204078820501d20724021821d1e5d08166e080770462222a0e4d0d9099213dc3038dc10392415402888630a5d072626491d510e214ba040d0d900ce0dac1b78dc30c1618348ea8dc10d22132410e8871008652c4047816b261d019e21988af116a019c00c801b0482072404080e906d625c41e491d510e221cc03a860d2b5213740af94b10127024423d4081848207242238205116a22bc040885b0125090610280670036006445a88af010210ccade824100a20984184840304a23fdc3e6885b10c6219423d870d011e52c462442618866019c05f924884a310cc20384df00e201d416d86951ae10906033843301d234241b5822910e63704305420580ce006c00c88af04ea03445bd920504a21b2479b41c980ce00642198bdb017e378c4b840f594d2349c5584067916a22bc040843300ce219c1b594a30806216c223827501273ad435f85211a56024c56f8aa71bca1d42049c09317ba2aa2049c7eb17ba2982033c0671ae210cc0498bcd0fc203c4181919110e61c2c308409381ea019c6b881c9012635c445a82050fd208c62c28606840b2d44078860a83df03c45a84093916a024c040843310e621bc31183690606014c0fb923d0fa60ad418382888393019c6b8843323d6101c0de886706d60c0c8dc8585035f2194aa141378c0e182c2c2882081eb019c6b8843300ea219c1814067810210cc44280d1188a019c3f68dc080cf019c0fb82d701ea065c92440f581ea01dc1b589710b0621c438640d18d0e09d2040c43307aa0dac07590d704ea038400f836903ee0b5c457885b0102023415a8b51008601dc04788b50a9a3452040c16906124cf2021c08b0112021c529401f8866007a020ccc715bd007e96f91ea802f37d457140158f5a21e2009c01f2616004c3548c928027004c00f88912615004e00b8013002a0104021801f2616113c4bd8803111e04dc0408a2d131628a46494081802e004c00a8043088e007c985844f12f6200c09b87ef0ff208149f48dd1267201cca658ced249501b62b785f68087007c9858be11925010652993d3008227941de8743003e4c2c11f8455070644844298c330c321caa019cc0d101a) (ReplayFast.packedGroup 6 0x1fc45854d6f8fe22b526b5cb1d0fe22c5a6aec41317a218e41fa4d5b896e1bfa072c0e501852dfe5bf83090caa19642d5801296ff058c5bf4d559eda076a6a5c0db000a54326a3c6b10d6a23d269ccdc1087234e24f4c9e91a7337043438885045225ee4bd871293d335c44f48bcc9a5f1ed45ab4d298cc64dda042c0750fc20212692c51f10f9345631987829a271ff4a1140d594c2035456f4d09847e36ba67fc6fb10f212b432e860699872abc4598ab7100630e66568aaa8f4f178c35a81010c3916be66188750b5e30e438c43cd87a20f322d7ccc3248616bc700928b29e61e9a61cc0390e124d8461c85af02f50bf639582fd0e490f9e1e390d682f71a7c331887d05a2178c30e817b0daa3fa442b8641034202cc62f83e7263116be3dd87ad161116a62d785a90ca133a6334851699ab032c5d34cd186863b82661ccc315f91e9e3d38b090f7a45823d3c7af0f4e43ea661c7a715fd330635e925e997f2b245a38a8d01de3f1c43c4c738da61b542b68c7280b71fec414805b1ebd32c60578f9a994f10ac70d887c992f11544f14c938d724a22644ccc70bee3d848764c858cbe354a5d3c85b174e22cca424ba790b22e9c562433186620e02641c02f1571320642d91ae8e43214c390838091ef081c47b90aa98fb48d47624c758b3e0bcc4784c61898637dc2e549c78bb6190431f89c7029a01ec2a04c5d8cfa282262dc67b1e82335a624d1572b122daa622c7b5083e083c85c8b56988711646e2480190024962620c1d717e930fe3578d070da9145e28b850a984f00e445c4c1d876e1d3c79d86ff26a23c6c16891ba981f0cfc067835a91ef214442a88f6896b3e3c37e86fb040e12d23a5c74b064a31d489e831111e2170c6c64265a1ba14ba0a9c7890f161fdc3fa8264807f00fc0a980c298133a04319887897f31cd481b4befa8b65472509c10b14252f967a88be48a4b018c29240978bca025a20ec5ed08392f8e4298c4292171b7448543ed804a0fb24e5c0392a410bae61b82ea910719cc441469b86e61a6a455c7472b811cce37289ca82db22ac0c341358e66536a074c7330269021e074808682b30564043415382a6021a0afc15f010d037e06f808681c7038c04340e181c2021a0b2c165010d02fe05f8086814f029c043401b803605b20b4c01b02d1045e00d8116803300640b44bd98776441a5bec65f2a7d2d762ed90529677176c33385690bed236618287c50f9a22fa436c6b502163372383caf90d3e2c12182c7cd0f8a0c121d0c76307411a5e4488e8528110b7e062850a836f1f3442c81b70f8a1e7416f958b0d2e1f445a387068d2f4bf434b8a9b15063dc45584697a66e1a5c8818a728d2f2d1c59d42df8f8a21643e68ba90f3a0ed445782df0d2e1c1ea248b248d2f1c1c34b47d196ba2a2a383c7f908aa4a74539469795f6483457642df8f8a1f340db8859076a22bc5d4879d25fa2f2446c8a89156e33a416f4693960a075c536458198a62b3a1ffc9f7155106de42c885b0f9e2f643e691e1113a2ea486e879d036e100c0c689e90a3e21e20dbcbd90f9e2df48f08be30f8a330c0288ba921ba111c04985810fa20abc3c783ff08f607040db8697010e1a4c6b391e301e221b443586bf277a47c4aa246938f9a2ea43e290dd0e161c1c25584fb07421a4c28f93bd0336339457647d18126111c3e78bd916fa47843e28cc300a22ea43e890dd080e206c0c688210f3627a46b3836b23ea1afc9de870710da3dd4aa24be3856208846ef830d03792f665d487c51986216c3c392bd17b22f7457a4bd98ff246ba505ca0b160d2ea63e680390f8a22ea5d3d38715952e961d38ab082b7056c0434ba18f1e332c20441978c0a4694960401f832e370434380e905ae007a5cec85110f217be2f786fa827f1a7c09f936a97173fec59346138cba44ca0dac3ab034a4abc8fc810b10a2214c6218f991c3e23d20bdc17b03061b520a1c0ed0d12182a09fc03915e9046e07783d500aa050c08d916d09b2435ca66836c823704fc1ea86271a2606d4309811a96f703bca1b4b4d86721b741ce87391e3122beaf388af15ea0dcc42c8b1f25622f72457c8af168b21d45a648af963a22bcaf54a4192aa257c49188f116c601945d086a50bd63ffa502d2c10c0e182c99584d31041081601c827515ba081402a838f0286189c1e6c0ef21ed081601c8cc316222c1c76880391aca09d410286231b161cdc5c58b9d07a600e458c81af164a4a046b24205835e00e412d8b7b07a60f3444e8b451c92200c5028a411392520c1024b7b835e00e442d889d173a2e2c13a80391aca2c646ca8c990cba102c303860b26564b8c82a80e916f620825cec03910b62e745a9cb5316312e7642d8039035e22744018b44972b3e2c5834b8d83aa1b625c5c80310b62d4a5c4c3d30c4e03bc8f993c11c0e0db25bdc4cd010d2d7622a8aa0932f265c5554b4595421c645a340f3968a196c9f780f2969f06bc5a6c03911752d1600d808f2bd1209603984772a9106be13a8825035d2cf60ca82e306ca10f2412c8252a5221946e14825904a2bfc01c8b19116a1aa46944825904a22d401c8b1f26d634a2412c8650d0e00e430384ad2656057459e885b104a1e7c6964b3d89b22f3496d4b3b95423e545dd45018a0229ba596c7b92201207e40e881f00252cae57e8aff0f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x244c48189331a9617c40678857075e01ac50a906080d7118423180a300d50ebe8509397075e028a1c9c4190136045443e912d0ae6454c7068099067618c47ee866f07922bb44dc89f511aa23b447489031266291c1c98da106ba0ee46a54393883221f4337912d0ae6026419d83930a191ca684090a08c4f106419d83f129320bdc840450d8332215a26acae70f622b8a250ca0d13a22d02246c0c50bda4ca405784d70c16036c1cec11d0c5d0e4e31c8f1d03ca526208ac41910fa0454896857301320cec1c98bc30cde27f44e0839d17560b3c474848d237a3bcc6ae82971e39123620c83931786270443e912d0ae619bc04c839d17560b3c474890111da24cc19d835913fa21d401c851f022a395c2f6809b1d5e1e747068e871a96427c5c284ad09b2134426b85ad15a20a341fa863910ae06647d48047094214321cec41910fa00e404d83b31d5d0e4e01c841910fa026c75783b3007204545778e23137a106443e912d0ae602645d582cf18be2434474890111da247c19d835913f2026c75788750a3e395c2f6865d117e4b3c4138213237a1d0c77980af2652036c26b839d159d045601c809b0132106419d811515ee26f45778e211c4644b443e90af193215cc3398b6911da23a449b893312020ecc1ac93131a95045601c809b01321064896887d215e2f0c2b98eaf0cde27f44e088e908320cec1d98c652376045204dc09b0726123489688b309aa1ec457e8fcf15e1066616793090ad5026e1c9809b083221d40cc4393813600e40cb8419067609d41c9860b018a0d6442d89ae8727026c3138a6f160e216c1c944d596023f3c57a448d90b6026c42c8067156e1d8c896879d0eae1c3a1d7c079029d026e5a3809b0dde16bc3ce867e8137026c4138c51089e4e5c0bb8b470ae60cec7f28099075e2edc47689830d8e1efa1d7cc51168e1e741d783b10736197419d84191f62216c5538aad1556189c7e78aa90bc2182a1d7c39b10ea17b442d88a081373144227939702ee2d1c2b990a106763f9404c84190136009405588ed11d2317c48f8933120224344578b49075e36841d880db22d617c40a780790146215a1d7c1e5148e084a04dc35906ba0ebc01381e5115e23b45a484d48133026428e8fcf1471026604d80990832113c24645e1818a0d740fe85a28ad71bcc83e450d8eb2143224cc4991edd0e76779839d119212642f0439d91d204f42b5888084fb3d842fb95ab21d5065e01c819704fa09d20cbc2750d12065c42d92c1042f00e445a80670c462c1c5928769156e07d45378103074a3624565946b15421ca422390c91eda18342648165042e553411a9298832f00e40cb8b110dba019c96088b5164a197456e873710ce1dec6ca839d16324fa43f78c248ef71da45c480530ef509f634388ba832f2484467803912422c9432e887d081628b45b892c100722484592865d032e09f25b8c921007234d45924921945a24825a6c165080d28b601c8057145a019a0cbc229032e1c52490cb711242482a0b0d2c10d120582516c76300ad26be1cd8ab6927b003465b836e924300e434384ad15da197442385f6919f09d461348ab8b7e1a84369481789a64ca23f6c4970a810cd619a85a28ec33ff467686508c5334e47c245b98d4a2df22d4c6e323a113f62df84dd8fea22aa26ac91f0425131670887b319210f5646a88e91226232424b90a68333233c43e8b2482af06640ca81570aae030a1ced50715950e3e00e85ac866f0b8c0ca8076866b086c112807702b64262198c8170f2a0a8c99c42e194d232a4558409f813e024485241b799ae12b4369951f2031046e51987cd242a1c3485284d50996024404f85ac80cf2c1c08d81b70ec20b8462b8331066e1c3c1c7839d098a019c6388a6f066a13f21cec2e1023606dc3b08c57071e0cdc387870d0996135419887ed04ea24821c7c2e111750cde0db82e118ae1f3445d43318ec222ec3e68c0485c3046c0db83b5036e22d45928aed02361d844d78b06836f046c170862316222a240db8aa1169a16e2170cb11036e2a8413a833710b61b746d441b79512216c55b83a3047e046c0db82a105c2019c6d78ba685c328b41ea862907462c4436e8b251d3634245d382e12baa2bb2170c0ef21ae183426991e085430f5413a82e101de30bc86b41b79512216c55b83a3047e2c4408d8b0714a227640288a6f02060cac13a8623127a06dc58f83310ba2173c8f082a1088e0e0a150d43d0802100c50282a102c6004a198c76704ea188c86891f10a62134c04880930b5216c48f0830f037a3b3496041b782060e8c11f81b686573ad45168d2a836f03a4198411b871e216c195862702362a840db88b5164a4fcc1ce86ef0846326458c887b0f3a314432e88cf114e182c30380e32ae613721cec85b156e0cac08d8aa115120e740db88b5164a0ce4588875b0846306c6ee475783fa34720dbc85b156e0cac08d8aa115120e743138b0715ba2c7c62b87570b8e08fc2778b4d162206dc6e28e090e25371654483250eae2f126dbcb5125ad0cae56e8b0704ea0caa6d6c4ad1fd9049e0eb83bb024d36a68c08ab6871f216c1c745ad8f2a1e642d6855888d3100423584690025315e45d81af18ae010c56e8d9b945a3ad46294d93820203f45a04c5790b6315a6c1c957098535de2ed8ef289b7136c37f4d739612) (ReplayFast.packedGroup 6 0x32bc26884d9060a25343b0833513f60edc3ca4335866a089410d81c30c9e01dc07380c2882f216c55588591976010a1ebc75b0fce14ba1e4c85b10b2010c8fe8aaa861b021ca9481bd90b2216c0de830d08010ee642c804310b609d455486b3077233dc55843b990b62164021827515522a9c35f83c907722ab21e4c85b04ea2a9c554866910b621640218aa90d6632d45579045195d0ee608880371f2e1acc8918cb521e2324c46b896920321b7435986690e2e13cc11c85410c7d0ede42d87ef10b230e4021434b806e0d2a1d7d1e50af20e3a0dac111006e13bc0da43a19c662b1a1ced01915750cce1998b0a87374be403b439381c20daa1c5c753124d05d67d782251b8100ee08886631bce21f431f864105a2159c0ba91bc806f0e2c01b803b007228544fe86a90c410e2e4fc85e320bd0d761a184788657056c06142eb94ca232c556415588e21004201815502be2d4444d8792858b275c54a429b8e621c34594415f85620aa40af81550a9a01da10bc08d011e11a40de4205969630e20d4c67b1d89065e08880231fce013201ac111004600d45b541779a72183c26c800d06dd050e0ac8076823727b442b411194723b6c34f86a90a39031e2648606817328cc05c87e30f9a1c3490a811b0aee50346e09548817320d463840a3964a4f948a6409ba802030a04cd0e70da901ae035866f0cda23b2035c87d10f2109c3dd88ec80cf05745bf4043813201ac62b8b1f160e019c0218b110ec60c141d0870d15ba12b46ac4043813201ac62b886500ce1bbc04d804315ba366c0cb95431f46194432c95331cda05745cd8db702c9026e03588ba8133019c583806b163e0e2c56e8043117501ae04c827500d6026413a8afb116a2bb4592882713b22854528811d19d102660338865116a2c943b4809910b62adc0fa8add09de026c550842307360ce40518197205e182a051cafb1d6a384a04dc3d701de435c8f98b890c1a1fac4c040998132019c43288b5164a2c1c537809b07a6216c0358ab7040a3624502958d1595026e432809900d6065c9a14099960e026404d8a6f10b60bac55b409b81322bec03387691d6a216c0fa8d6115b902660338865160e065c3058099159654cc2a78557013629bc0eb80b9154203c405180768173216c6348ab681470f4c42d82170ef5026e45a8b890286038c21f8e2b00ee0cbcac0409990ca065c3058b07013229bc0a18e2b114e3b7489280e3147a0ac40b191bf081102660cb885b156e219430580c500562c1a035c85b0655015e1a681150196026c12d81150146015c013809908320cec5838bc3225a21f4167857311aa06644898857017201ac00281e522d1026e08a80a301362c8c20c834d10fa539420b40b9883221f402b90a1272e079431c806a814744b420c887d0ae6015c16780270146026419d844f21424e5c0f2817711da260c05c88570c72291c03540b9859e1bcc3bf87be80d7015c89682cf083221f42b98099004e23b449988e9123a2354489833b0426326414d80b9029e01e40d4872880af0cec20c835d004a36840518099225a21f42b9818100d61bbc02b80c711aa46f4489890302220ee442b877f07de0fd40d480ab0726053a088c11501362c8c04c80a3083221f4896857306760d74012806b0dde060406389ab2379031e632833b1fca045404d844f1645015e035833b08320d7443e81810cba44b43ce80c51b42026c04c85f1015e031c1628fe507ea06a431c814f1222240406d811d07722ba457b80571f5a301431740c7815e17c40c08573004a2354481908280d70cec20c835d10fa06040128da100d617c40579083083221f48968573022a026419d88fd1206243446a90af058a3f9458883f508c618e40a7406b867610641ae887d030244b42b980251b42026c04c885700d60ee40638a0d161a442cac2406b8676215c89685af0eee10641ae887d030215cc01280a3022a02640888a01162246f41628fe507ea02ac37486e7119a23444898903126601ac1c9cfdd01b5044620c887d030244b42b9802501320cec85790ab11aa23b448989031266352c14d8669075d028e08a809b0132106419d912d10fa38348a98573022217b4051866f072636841ae802516d2235447689031266352c1dc8a0d16461ffc7f18bdc8727028c20c81151c1a454c43e912d0ae60264337802711da24cc3138639123e0cec1a68857072615aa051c115069a028c1c9c25b0195028e1c980a3225a1ec420c887d22a63834230439387c20d3404d8115225a1e743d8841910fa197408885ed0ae6454c70680990676274457b8b0d280e08c402b870f0bc207f47d6835d03022354476890312660e746a541118132026c1db89d1022a2ba40888923121a12945918393083221f4896833b148e0f241ae85f1019e0ebc42b806b07e10ede1c98115225a1ec48a984191c1a21f405183b715da291c230c3c902ee526431381e5230a24ba1e4c027225a1ec420c887d0ae6454c70680990676235447681991226247c49988570426189c05c83c8876f028c013912d0f62106443e857322a6383404c833b094a0444476890d1246247c31383af06b20edc109800507930794a7443af894a106443e912d067617c40678857029e06a41d740a38832045443e912d0ae6454c7068099067636841ae83b9004a060446a88ed11d2)) (q (ReplayFast.packedGroup 6 0xa0e01b811111e909d6088803711e1095e01b811111ad090601b811111d501fe01b811100fd087e08888d4840b04444764065822201920fac11111d107be0888b68837b044462f41af806e293a0b0c1111475046601b88c081e7044401b88e6817b04445a1406784ea034442c804310b602f41da862301e604640338161037a06bc0f7865d0c0e182c26480f1010e01dc71582a7043a0cc49b141ef817a019c42c804301a209d41da82a10c4603cc08c8161035e06f442d889d03de299452a927917a21fbc20b8ba683df03440818859008602f403382a110b606f472d8455186e4e141c141bd84ea02f431180f30232019c0b088590eda0f4c45d81bd0efa4b046c28e2b28d64154111844305b20db44208b610c0a35220dec275017a188c033885901e604640b088bb0086216c303860b099203c404380771c560fe47ab8ba70fde08120b0c6872a9207bc6e1406784ea02f4311811901e62164021885b02c222d4033416190b222ec068885b10b209d405e8161037a1db40fa80d110b2010c10f916314c5087e0688859186e010a0dec043186e2a520b0c275017a0ed442c804310b6058434381bd168a54c20dec27502c24b0407988590d0e032c5d382a900864fa420c87ef082a192468891da82c309d405e8623023203cc1da80d110b2010c42d8161035e019e03387872779019e13a8067060906be61b8b5e82c309d405e86230c1603cc1da8859116a032c5d38417082a058c8df81da82331a145f540f3817a046413a83b501e616bc3118a0501a22164021885b02c219740d783d31afe41520d7cc371e21058613a8623140a01d4303860b26561324a9480bf23c20a9410e81bc823309d405e83b501e616bc5a787670c4628140d7885910b604640fa80cb197e05840fc865d0506181a0fcc5af10f105863b382750c46216442d80910b9e024c12b830f218a058429484c902ca0a947b3954c82c3173c27b85b102ca213c172954c823309d405e83b501e616bc311887910f6197420595110772182a079c1af10b223cc02140bd84ea058405e81af048203cc3ce87db05ce0b6c172936902320da41b7886b241613441864119a72a04648968ba68233100422388592226010a079c241017a058442c80430b4608a416b82e301e61c349cf8401088e444a079c1f9048205842d1822500aa087c11480bd04ea216c26885ff0c0a0cac0618867066a3a240798118866b216c8149486865709d40b084d10482168c112821f045221640b28cd483f309040b085a3043e02f413a81f92656134405f83b6848302f40b08275258209040fc932b09b220841db4241817a09d496082412656219409b42839b021d82120c2752582219430341f9a4ee1c3205ec16104ea2ea42d181f92582229c76e87610a9e01dc05e80f104420cac0ad81c3213102f613a8161175207e49608edd0ec2153c45385a3066a01dc42c822b19aa02f40ae898b142d07e60b08ba90b462164112822905ae087c1718b61169a33520b0c27510b2216c0b083c90482205427d83d70f9610fc3b08fd50f3252545d3921503f20b6416a828300aa032c8b6836f23ce281c04342838ed2219c141443f82c20f2412084150fde21640218791087e058c6888408887f09043f780d110b2010c5a58ba687af05841e48241082a09d4068885900864b047fe854f0f2210fc03b9141216a1a747378ba684830f240b08275082e118496084630ec219443c9824107ae286a231c3c902c2118499c82751f46219472044618f96280c3ca902d05aa218c427441784ea42c49f48cef2672057432c8b7f032a10fa1e4c85900860f245688afd15fe13bc39b89dc8793216402186a910b635a21dccf6d16fd08ce2d7912e82c3058442c8b5f008630dc068416184ea22d40d7868710ca550c7d189cb0cb21f5409b40d190b2010c42d8161156a22d455887f91902216c0b08ab5116a2ac442c8043077208cc033c43701a2019a1dcc85b02c22ad445a8ab110b2010c1dc8233116a06bc0688b5113950ee642d8161156a22d45588859008608cc13a81af0a9e0c167518076846728c4554416190b62aac4cb83051552292c331823310b62aac1e48ab11986216402181611b323a3a0b0c85b07720f2455881611986105c5d3841905620aa455583051552198c43e840b08462a2c078897088331e6441d879a882f216c55583050f022aa2182c85b10b2010c5558d99082e216c1e48ab11986216402189970f2a1e4c2a7830500ee0aa473a430590b60ee41e48ab102c2330c20b87930aae1e54182885900861a2420c8ba7087e03c433f8a8a887f183c30586231f45106685882b10386039c1954417860a216c1dc83c91562330c42c8043132e1e7471586890ec244bc5d3815d17410c1642d83b907922ac40b08cc3102a0c149e28d851f7e15543e486890cb21944410815d026e183c50d862307af00748a7430590b60f245588cc3102a2aac5548663060a36443c9430590b62aac55486631496265c119c5350c7d058642d83c915620ee442c8043076a2a9420b8aaf060a05849e2823282c3216c1e48ab107720ed45528859008608cc0b083d701e21a241dbc8650c1508ce9318aa882c3216c1dc83c91562105c5578caf09a20c144a6875b10b20edc0b092c1019627ec11982e3169a2e9a1dbc85b07720f245588417155e) (ReplayFast.packedGroup 6 0x9a418d8321023e0cc436c4b7d8f3a1f346f38ab496e3096c01c8aa900ce2acc4d6874f16e22ac45be8b3116c2189452c83dd1556265c77f81d725ca1e9c0e98ce308161b643f1865d22662a8c44580730f3a0c0c66c8a8b05fe31141984b7f954a00bc5554b7d96e22ac401c8aa9156a34643318aaa96e300e455488b116d72aac4d68ab516d3379c5b1c7bb0dba05ea5b0c0391496265ca6b41b99d021ccc29e81b88c5313643144b558a7218fa5a7cd7715d12d3643c887d24b60b442b888ae9697114c159848a968b1cec5b2835721720cf4a7b82490e4d2d0e4158865034712240d184909683493c39381f503c64612011c023004e09b250cc3a706720d645ac8a191c7a07d4054900e967f0e9c22a91c518652cf603f893a965b03ac5cf4a5d8a72199c31f4a558e6a48946338ba294a7075436a46999aaa182c34c860c94a30cfc0a646998b061a640c68b80802b19dc00a4a4f9926425413a4a4985ca2592478c6b30dba11a4a5f86d7248e18fc27988f0948f0c8c5964a4181520dfa51fc0d9060a240a51ec901050528ee80c8bd7176a3a321a5c14b069528e66b18de69463203450a4a2d815605cc0a64a2b8daa075c44e418f831e077a50dc4bf0cce335a50acc9321e20a82509cbf3142309d4aa34a0d8b9201944b94127808e049a253c4a70e19281e49682a0827f04fc5804a058f423022501c6570921280606780d70e3527f613a88c493f3307c1eb475b8c221d6a4facd97105231624f6ceb115a1278e429833d067e1bfc00592ee871f1a3c6e0868725b24b447a642a78d1e370434382a7071d278663f8b0092a71dac2e88532879b013c1e889530799272e102893a9387242414148638b9e14c22d2c42306be42e406286ff095a32520dcc7f11d024d047a1883310c602920a0c5a5038633b40dc81408313219485f40e186d60da491e8407042e528c0c4801902d20382286c50d05410246048808d19d926ce1418bbd049126be42a80d0935701944af499fa44a0c42478c8f10a81262e4b081bc930308144c187c292fb2b3c34f8ad0861707540e7830a82eb1d940ba497181de3704444894c92cf01d44be494d87a24c9a4a4c0870c1524be44294f116a10ba644582e91b81248681480c282eb22140ba48f58d1e1f74269955291e72c0c34e86a3199e2bda478c93f054123b6077948c8e2b136438a48eb8ebe020a474d2150e25239e59e871291cb1d747d748d789ae08c40e648d58ea630543198c8e8fb31e9c1df81d70cae123c3f184908c67073c32b4107820e0a92161ca9323d62af2001c73b00061fe491d88908007334c39d87d9179206c412b896905421fe4740934110f621e40c182c30aca18cc0f780030a7d1f663fc883305de21fa38ac7d90e2923464ec88031391233e59193351621055e0b18403218a153c50b815700ed2336249808691971ff4aef44f1846a02f427880a687270b8c10e83c7072523261d08856918b1ebc3d681bc91872c0ca7e869f00722bda460c6470c8611e433281f490b307540e7958f0379105e6f083d717fd0eae42983ab034a105c70f828281a3424430f406790b2019c75a80d11866010a45dc305122522d65ba81189167178c549471b854a06f21aec2750379044638d913b0dfd00de01b835c80d7044403544a1822212820ccc111033122be08891bc84fb00dc088827c898b044401b84c487ab00dc08883d4914f00dc0888c96914300dc0888d46913b00dc0888ce8910300dc0888d9280b7044401b805a90d700dc0888c7290cf044401b8c8890cb00dc0888d1290c700dc0888a4082a7044401b815290b7044401b8a529083044460e44b5822200dc25a483b822200dc63a474b822200dc3a54835822200dc6244517806e044428b4525822214923f5c11112cd1f8e01b89e0879700dc08883ca8b8704442e147db806e0444805428982220a223e5c111006e3e9a293c0370222149a0d2c037022206923dfc111006e29721f6c03702220fb23cdc111006e278a3c8c111006e29223bfc111006e284a3bec037022243aa1f9c111006e0fca04ec111006e02723bdc111006e2fe23b6c1112981025e08880968ed304445aa4167806e04440b34767806e28aa3b1c03702223e0a02cc111006e0162188c0370621028601b811101411d8601b8a10827b044409e430b806e0444185475b82223a723acc11111c91d5e01b88c28e6f00dc0888e4c8e5304445f74717806e3b5a379c1111e35012e088804a8cff0444af24657806e044476a4277806e09da327c111006e267a324c111006e4eea313c111006e3ae2311c111006e41c22ffc0370222438a2f8c037221d0f7e01b83de8bc300dc0888f768b63044401b94f4829700dc088814a8b47044401b8ff48ad700dc885452982224b2228ec111129114360888037256913de0888037239d12ee01b81111d7911e601b8f1c88d3044401b90f288c700dc8e14461806e044425d4443806e04444e1443f822200dc4d94419806e195a1e7c111006e0f3a20bc03717c50fe60888037217507c608881f087af044451f43d3806e3e1a1e4c0371e410ee60888f2c876f044401b8be4876b00dc0888f62866b044401b8f64866300dc80f432b806e04447e5430d806e2342005c03700150c1601b88cc85cf00dc46242e5806e2322152c03716c50a8601b8111167d))) (q (q (ReplayFast.packedGroup 6 0x1ebc102893b027a2404462892b0f1a108c64c865d26921b942f683b3033e200c12e835706be0cfc06d81d71c7a469c998846700f606c40d6812707bd09764de8aef00ce2bdc7118b47027a24744808c510cee1ebc0f7934915ea23143ce865d0846326457886e50f1a0ecc0fe848d067a0cfc10982a52662239456784e90e4a5374402825d03460a82246caf10f1a108c0338af70766215c246835890072bc43c6842300ce2bdc1d9833924d2123442b478d90ea147c62840f381e61ab415040f381e62242288caf30dca2bec57786ad15e6200c4498f4b0f1a27749c782fb093a14fc49f81f0898b050c87a43cb897a1b7439a85c7198a4b14106820f040e131428883cb07724c92469c625018d15ee1188af089e32de41c1885310aa0d0c1a289af048e0cb41eb446588ca490220dc3a701fe326a0afc2ff02bd0ebe06280ef005629821c7c691071d00661d7889f00310ebe00c844715f605b65f08aee80332bbc0338af7137a0064578816d15f20ebc57d8e0109e22af420d8e1d209a20d2278cafb1d6a574a1d7c06715ee0064578873502da2be436e801d137a217455483af1d5a1fbc40f881325061c94104819d15ea13d462784f0875f2174554806715ee006457886dd157a067c67c8a9314f608646c78ca914c105b60b68eb5075e05b457d857b15ea1f1c67d87948af733dc57d43af82da0ac460e8abc82db05b454983af157a2dc42bd81f710ba2aa44fb8ca911a52dc65fc8ba08af705b454983af157a0064578806715ee1b7400e89bd113621742bd8aa90b160d046d78097812e215a1d7c2b123d505b60cf8abd11363ab200cc019075e2af40cf8a9302da088460d8af9184a2dc457a8c2914f621741ff4c1b8f9a306a612caef15f22dc438984ad09ae355c56743af803200740338af70562377c50b840b031643742b283af09b22d843898a9303fa2d945d04019803a307455e8ead1bbe285c0c5801921ba15949ec84d9107a404260eca2515f5306e15382212a9213647f64a2587c22bbc5128be082db019c57b8731179e1cd40b68a7b0b9a2bc2604c5270e4925264a48aa8980b072c07f8122941b1bf462c8c6714192e6e6668712972f07f488245dd835a2e6a0d3cb970bf5053e224840d06723d3c72a8daf06b2250c1f880cf034e053c42b89110bba0b925b0d1e109b21c4c1b2860e808f011c06e494990ba2bea063c0c716c11dfe06389488b032b3c0338af7205626f42c08dc70e8213bc60688510bce03e4395823502c20e5c1e28a7a8c4340ac277904f0c421fec3bf4789878e2f6ca5191908b5b2bd4033873b15ed165e2f388568acb517c2d6415f85ee15920a1c2af0552057c009854923d2050a2b2c7850f121bac2b285971317262c29f4bef955229847298e18979f019c3a18af697931eec0f748eb979e2522242c06715ee12141de8a7a890b019c57b8bef17921214578822711d621d428f8d1f27cd12160338af70e6a12125fcc067074e2bda242caef11d62b7c43a851f179226f486f88790f621eec43e83990816109c2428bf900ca12f44b9809897f317dc2fe80c5283a3c9a475c06715ee23ac5f7c3a7155123ae0338af711d62bd45f78bc9073223b486b8def15e123ae5e4806715ee2fe4567839911d62bc43a686dd077e298407790d71b1e102c0fe86ff095a2ff6691860e97f32f240338af7079a2fbe1df8a6097c71b7436b8834879b18941e68c109793019c57b83b31525234e5308d8f14f516ee22982a089bb4a5c1a1837c85db0f443b288d2833f0f840cf8a2515f609062248ba0833f10340338af70766122c19d835902f22f2477b848916b231944de83ef27f607940cf80ab05da24c40a789111226247410f8241042616ec26e4bc987c22bd455e805715f22f244588be297cb24d41934be380ce2bdc1d98abd067610341ac8afb144a1af4244848b27f605e423180ab1f892f2655e805715f23a144588afa90e3075c530436795e20d9c56786e10dfe12542f2862515de21c4810885d1d692ede4588af4976b1ba41724baba29217b435f89bd059a109c0fa8423081607f437a85fb2a0a2a4a37ac4b70dea00dc42b4ba99f3248ec6de8830974321745544b9f95e200e4588437f82160dfc5cdc1b119b92e262fd935901b12e165ef8c5b06b92df634e8eb52582318a5b0c6070c16134c07380769497047c5b086250fb3265c5558b7d156200e45258aa9155e1f646fe8ab48fb32ac452c8067156600e455487a7155e22344d683bf03ae338c32e86650cc236fc36c86570fb2123c248840b11161e744a887f705ee4d024a8c07f12a12df698e8aab00722aa44cb930514b12dae3a08d0c94e71fdc15042518cc6379c128817a823f047c3128b60823f019c317811f14e6280e4cb8039155629645548067156626b48478cfd0f4e2ec40e980fd09e62dac1df81d7187a3fec32e8b7d155a2e1444588b10816280c5584b858dba019c5598735135a1e743e38ba31562231c3944b7d96fa08c25b5caab156a2dac6f38aad0f3a08c25c0c71303fa3ecc1af4b718f3a437443d80f121a90c8636e8bfd05fa26ca08fcb71155a047c3e2933316c1047e01c8aa916e22ab4558811f16c10c6e01c8a4b29ad047e0338ab30eaa096c4d6862509ae296474f8aab132e1e9c8478cfd03a603f45be871303fa2ec4279816104ce) (ReplayFast.packedGroup 6 0x49e03384ff095a4dc205ac9bd15de19e433b81ef126e019c57b87350dba096c24292c50dfe21dc0fe91a71b1e21c200cc06715ee1cd4377809700321c24579805b1526078457c806715f62bbc4de8879002a197433c92811ce2486c43d84ad059a183c3b680ef04b6565204bc6dd00ce2bdc3778afb00b62a4c458808b012e0e9c1de83bf155229ec05a8a60812f2bec04b8ba0816b2dec07781fd04461bfc6e08c9e812f019c57b8afb00b62a4c4588af5012e0d0c1a08345157a02d42238377024e46446f181fd1b8232745ab412795de031407789a314c102d6549843306e6019c57b88b115ea1bbc0458aef137a02d45ab86fb03fa319c8c892d3018a03bc12d8a610422075c0948919123e0a9447084b1009902d621988b115ea2bbc4de879d0f6a1e7c6b88af31b82055407482a922ce287c51b82230b161d2c53d409780ce2bdc57d805b152622c457a86ef01162bbc4de80970f3a1e7c5798019016a2af46b88dc1055238a450f844704462dd453d40b58f3a215c2248daf193602d409386ff09320544245848f081620bc70b41518f661ed40ea88590b860fdc0f582a4824f326c05a80f91b5e11240fe81e302a2124c15285c3024e07546ea4151810e0dbc7b480c2824f02d42f287570216185417385c3054216fc5c6409780ce2bdc57d805b152622c457a88570dde022c2f68aef137a2d5c37d81fd0932025c55e84491936319c26e80b5054a24644aa82110c2a3ba4057c56f0981025e57783af232101ee445840b2651016e03d8af900ce2bdc57783b315f626f402d809711622bd439d87f10f4a1e7c3d18d0f08ce3bcc24f885d1552307c9db8de101aa02d40578c7906b2114c210847d066220da06ac3b3054a0c3448c81bd1252084c2108b44812f019c57b8aef137a035419f8097176d03560338af715de0ecc4de88b115ea1cec77987f1025a025c2e285bf000e02bc1ac8e81018210844c540978dca1cec3f8812d0b8a16fc74087851a1e2d9c24e853f03d6292202dc07b15f2019c57b8aef033e2af41d98afb137a016c4588af50e76232c06a844708de11c423684e7146e2aa42c5833918f246d45ac8245024e025c373871f054a20c42e281bc824f1cec05a810510ae0cc438f883081ab2bec0338af715de01ec57c8af311622bd439d805b119626f406a812702a2107c210822b0f9a2bc436e86fb0dfa242c1a788570932179c36e86fd040e1bec25a82a5054206f4355856e82a3119c093806715ee0ecc4588af50e760d6424684e915be033c3248af10f9a05447fb44e980ce2bdc0cf8abd076609747fb93291ed62bc2246c06715ee067c55e83b302de3d3c5a88adf0797222c12ec40105523702093c19f04ba2af206acafb00ce2bdc577819f157a01ec57c8af311622bd439d805b0766232c4de840b25b2157c06a87ef103e33641c58831106606742df83230cae0a8414184e71236255c5de8951168a0ce46f082131e9e1b7437d8499098103560cf8abd086e4b645b78afb1112067c55e8ead08162db43c982af07fa15242a685770026019c57b83b310ba2aa419c83592652031449080d480b701ec57c8afb00b62b3c5db806715ee2bbc0cf8abd076626f439d83cb024e111c237847108da38f427384890916489451b8aa9063a20ac0e7858b0672378463c82a1076a0d640548f3e824f0f2c0338af707661cec5798af9137a123427487ef103e06740938853067a0cfca7b83d70e49049e0338af7033e2af457c92d90abe10d41d989bd06ae049c56f8dc1102d049e1678f4f037a260436e8207024d13a657c806715ee067c55e8af30796123421b92d90f3a0ecc756846706b20314943888916da1e4c1fe85490a9a15dc0618013265240a406a448d8f3a222c44d815088cf0ce45d04151833e054455e43df8e42187a1e5c79d15e62be40cf8abd0816227c115825d82aa207a115c40b033e2af4445815188021e4c0cf8abd1bbe15e40a191d6824f0f2442b405b95f22bec093840b083e22c402d879d19422be202dcaef15ea171c0338af70e8226f436d848702a2016c2b88d56824f019c57b8aef0e822be457d822b024e17042b890328457019c57b83b315de1d044de84e703aa124417888b115ea171c60a81c90db606c40c0835910a60cf419f8c08824f019c57b8aef15f2067c57d89bd024e2edc1d987410b8e0f2c1158980824f019c57b83b315de1d0457c819f15f626f44588af50b8e049c115d22506460b3ca7081a31a161ff43fd8950824f171c102806503de260c4bc8b430f861a0c3bd8f2b19e101ee0338af715de0ecc57d89bd084601ec0938c5110f619e433b87410456454c5a485c703ea07bc5de8b43217e2d140cc8b408457019c57b81270e822bbc62886770cf2108c43d89bd10ba2aa468e82cf03ea01940de88af12d21b741ef41278f1a2bcc00c819f157a2b3c5a3879d04562bbc0338af70f1a2b3c71189bd18a219dc57890af00ca25a4102893b03ea25640de83b3168e1e7409386dd04ba4c4c53086250b4a0f7e10386f90eae26ec42b8367867e0b9212ecaf10bda019c57b83b3041a3f242d28367098108ae1a684d704621c4c11594a711522872093c06715ee2f3c39a857b14f501ee2118c9915e21e340338af7168e4d243ce8af500f61d049998ace80f72bbc0338af718a219dc4de8e23168e)) (q (ReplayFast.packedGroup 6 0x2902002c00500321b2c0b6400580b62af41e3800516e6010457c80e107ce03bc26c840b17f903860208af900322bbc6828ade800b097c1e3805b157a0064446800508660f9c070400584be29ec0338af715de2bc43a783c700b62af41a6801915f2001407786a9250237ccae98af284bf0d3400c8aef04be089c5788041251600141e686a9112a111c2c04005800a2be2020c3c700b62af400c888d00ce10cc1b583e7018a22f497b865d0081097e1e38d8f04be0da2002c51f000a21f212fc05b157a102c2198d2515f1090600689890c2d08ae2278463090e243c0f782bf1fb5084e1e3800d1312165202dca250031011e22791c51d09006657d885d00322aa40238af9090a2bbc4de841310f602d42b98bd0803308ac554805b15262bbc1d7805b15260064578804715f208ac55e82130816478443e84d90ded084e554806715ee26f41b5836f044e29ec10983dc84572aa40238af9090a019c02d8a9300322bc44de8adf0a3e496c43e88790816109411580c506d60dbc11383dd023a1afc2fb8571037a07d448080d9015a02a44db83f8845710745774213836a2b3c04bc6252045011e57d805b152600645788047157a025c006855f0816019c57b8aef137a217455483a7016b0d042248c9b07de0fc42458489057e02c442c409795f6025c530831314f60ffc1f383c713122b7c1b58bcd018a222c32e8cc6812f22c457a806715ee2bbc4de83bf03ae025c53d822706de4f9c2de80c515522bcc2248daf193604a46028dd5091e08d407d8045062a16b41428765159e09142938d0e812f2bbc12092e4808f2bec42e8afb00b62a4c00c8af111622bd4033843315ee2aa4599804714c20c4c53d83250eaa2e5c219836f01d62f344bd408b8eaa09b2023c06715ee0064578805b152610cc4f48adf15de2aa45998afb11622bd41f08875137a04740eb808b008e0b2424784470806528c8c88d3106d5022e57781d7023a019c57b8b3309163bfc2238a7b0806089c8cb4047808e19d4338851c808f075c6ea86db1a7616fc2e2851d02fe17f46be8c050932360c15040198116006456f806715ee2bbc0238a6103ae0efc57d89bd15f2147c92d92571a3221f443c821300ca21744b98aa901322eac25e874d1ee5022e0338af715de011c53081d7077e016c5498afb0116102c219848b04822af2045c6ef15f6019c57b80971162022a04bc8750032019c57b8aef008e29840eb83bf00b62bec4de80970f3a084c94888b111162bd432e86db105e124424787e3016a147204bc01915be019c57b8aef008e29840eb83bf00b62a4c4de8ba303fa231c1b780c50246022437d84bf096e176442b85f903ce02cc33a84610ed902264289118808f2bbc00c8adf00b62a4c57d8047012e08ac4418af904be2af4219832b01120f4453d8bb700ce2bdc57789bd064a33646c693210922068c17f844703aa0b0c198828d04160b4a044c06715ee1bbc56f836b06d2031407581fd0dfa22c442880890c2617e2195c3992471097e4de806715ee2bbc00c8adf008e025c1158949074e0d042248c9b091612241f883ef09ba075405882bf1262323442c422b80ce1cd457b40978dba025a109c7bb0f6608aa04bc0190d7e025c00c8aef15be011c08e805b15f626f4763885710ba2aa48ce83430426114412f819f03aa46c433a93590db612dc173841884bf1ef43da822b976e2be2109cec7091648940ea819f83ea1df44808b88824f073c2ee848a812f019c57b8afb074e2e82023c05b0032001457c8a930816019c57b86ef15f6011c32e888b0f3a22c409382cd012e3f04044412780ce2bdc3778afb15f2016c205865d1162022c445879d00322b7c57786710cea26f428e81bd024e16a437185ee824f26f436e86fb096e09da023caef00322b7c05a80470d7e3b1a05ac17f0081011e00c8adf00b6001408e89bd008e12dc05a851d037a01042f985a90dba09da05ac01915be019c57b805b000a2be42058afb059a0b4404b80c50bf221444588b5715e9025e54993c113e629ea023c5f70bfa21442ef80d91206087c16682d10e01001608e8adf137a33d4212842710f21eec0fa8901000a17dc6e785fc800b04745778879084a26f421387bb03ea24040de8875096e011c00280d90839011e43c87bb0792447c1f685f880331bbc02d8a93012e006405a8a7b008e03bc093840b06de07f41168fc912ce327a093c05b1526011c077806715ee025c57c80b514f61bbc57d89bd10fa21ec32e879d0e121ec4608860f15ea2b3c7d188130f2e48f40da8b7b1551011e577809715f2121405a8a7b00b617b457d89bd14c2075c92b804710fa27fc24586790cee0c640fa81ef1202037412f832b10ba2fba023c09715f2019c57b8aef090a02d453d81d724ae1d3c00c805b152617b44de840b084e1b74023865d0cee21dc0fa8ba30df625640fe812706de2334260404783ae495c68c8ce3233e1b6c0fa80650b2224044b980470b9502d604b8af9090a17b40338af700b62a4c57789bd0e6a1b7405a8d191b2a21e443e90df0f76102c21381f5037a0194480898712e6054453081d719c6037436d80990b22141417e881117fd054607793c0816b016c549809715f22bbc12d84850cba19e433b80b5095a049c30780c501de29840eb812924ae065a05ac06715ee4b143d887bd0169) (ReplayFast.packedGroup 6 0x10fc81a807910210f3e5d885e3160a2c3c54386650cc233f484786dd077a13cc42b80b3087e0f3c0d692250de50c568e98c2d0072001418a8b05161e1c1c54386d50dba178c67e8bb3211e550436983bd03aa18fc32084f30162158421f431580ce00e4002887d0816165c3218f89010e52e418a836e8c874ff432186c08b2f0f9c2cb923d0f291b2e5458c3515551b0e39a8857227e11e41228de11b6a167440846c199c6098a222c1eb0db50dde9e8811580720014a888bc3157e045454a419186ee38ac0b7879d1162027c01c800503221b04222869915922c3c3838a6d051e178c39a86dd258a338c5438ba310ae19841a4902108c111160338b21158e3abc5e8419180ce00e4002809f11621e741bb8e2b03221a645904191888a1a640b78ac9160a2c3c38392c50bc61cd436e8ba310ae07f419d8349211e4084a40856f153e03e423083c701d62a1c6f8819106e1111634c8ac90bc61112360cb050d3344bc6f38abe8c67215c3088b750bd60a9488643778c6638ac0b787c90f3a22c404f8039000a217434c89d5160a2c3c3838ab5258a178c1d386dd0e6a03445d1885709e6079c1a282a5211e15bc1bb8a5503791a6643c84670a3e395c07886dd0e6a3d1c37e467999fa2c12319c06711622c843ce8039000a379c581462b984618ac5878e571bce35ec694863f0ace314c5d881eb0da518ae61186dd10ae0ce455a85fd9bce15963dd817a888b2ad41948b0e86c30bf440841678dc21b8c0b342bb8ed61b0a12ac06725da0954559425f86721d6a04fc89f00ce027c22285fd10261f147c487930286159480887130eba1d7c02a82bb08060d848f0843106ca15e487b825f0c55159604f8445116217f440987c51f121e4c0a18039000a148c2bb85650806037c20580c301f218cc43e908f160918ce4588039000a147c80a85e31a7a35144be4445916218cc40987c50f2614d43778039000a22343bb882710ba4bb422288470a3e18fc61587071d7e2d342fb444580ce17f440987c5013e3e243c98143116200e4999862f113e123420186990aee478204fc8130f8a1e4c2fe8039088a1d74387809f2021111640987c50f2617f481684450ebe204c3e287930a6a22c433c8039000a11f435fc039000a178ca40866318a62b4233cc039000a1c1c321866310ba4272321c69f27f918ce40987c50f2614d445886128c2b2d3466b461380ce00e400285e311862c84757863e8bfb1f14a2545f38b5e119a2f7c067117d17a601c800515d6147c844441781d2105a2efc79502861e4a2eec81104ae263a2e0d36d0c3516b6582869317150a3e0338b2104b6209c53683bf13aa00e400285e3160a1a4c3838ce30cca198432f87a70c3a36fc67e86d901fa314c27981eb0b96231c4b5896d12e609d415288ff11c61ba4121828f03e6013419e80dc8b4b17dc2fc80d30ef90d2e05b853d0a720d2a2cbc06702a24b4a2cac625240d161e21989e88b03019c45e457b80ce22da2b9c9e50641052e0a581f68ac700e4002451183aa18ca0fbc8c10cc2190a03ec1f700f913a65038298898b37840dc44bd8da61b0436a44b5892e158a15bc2b7103d127e6a98ad2891b181c72885870af21e4a243c5870af21e5a242c53508fb178c31f446f95fe1b94a6344698b6a004a181d1e10605119e6f3887b08462a52231c1cf08b2122a20ecba7158d010e0218b22883314f429c871a81b7009c413820f040e083476185db08f217a42f5893905ce0c144818419159610348d3835903ae075406d44198d460ffe5188890818f370406343f983fa3fb21f6c3b322510ebe37987c109ce07544c1845908ae3ed403f434f8fee577a195c6d3171a48d40de4189864a1ceca7b8491034607541988188862b48f485b41778c1e05dc26c870b2a91097e7568dd10f8a2d843c98143080507ae0f7921281e709d477840858da6186c2c7886a8033108c1d98c5110f619e433b87af0b4607bc945845701e500160028019111a016e03388b8800b019c57b800515260ecc02d801915de4a2c7009243054224b404286dd03d61ddc12f8315067a081c0f992c705390c5600c806715ee0014549825f137a2bbc9459243010a1b746da82c987ae0cfc2cb425f83d61ddc0338af7010a1cd45778019000a2a4c94592431c020a0c4848875137a097c619889119ee1c8c16489b308d23eea164c7350dba0ecc19e802d040e4a5c9638eed0dfe0b0e2b886f284db1cd436e83b3258e2954107833f111e1bfc173849517fd07ae0338af7010a1cd45778019000a2a4c94592431c020a84496805b111a2bcc65a882310fe0bd42884085803222345788eb5010905b612481eb001231da042c00500b62af400c8895112232d467b84470fde2bcc57a95d30f8e1e5487a814308064b642bb8e2f0ebe0212070c5cb0da62e34341400595de001453081d700ce2bdc1df8019137a4a2c070845704da2be45fa925704ea05b46bd8ffb037909b600c80e1088e0d3402d8abd05862f6c12f88910fde32d43fc8af315ea574c262425f9d6e0062070caef00324a2c0028a6100b622544498be704be038457c425f95de075c0338af7077e00644de91c7084a123c179816d8b624a3c70240e195de075c0338af7077e0d3443a848f09160bcc41d82c9126a251c4b5842d00c205fc0c186db105a49942e54041815a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1a40bc65f1b4d050e1588142902b308c2f44813974a148a401c4ff0a251dd639a8042870b0e1424643db87b617f2239c4730bf9196e72385728903539402142bba5d615ca127ce990085086e4f585e8836f2cbc2464193966a11f20abc3b300730efc52b82c502ae00e4547415782ae2a543b88399058a371c07c839718a6111c4598be11329055e162823502ae2a3c3a0956282af0efc52b82c5007300e454d87c519ee53920a0c65b0009037e3a084ef209e3eec406880f138500e61cc87711d76120401c88b129ca013c3b58a9513ae05043fb80df152e32ec54c87c702ae2a440c982bb0a66023c40a84c9203a3e24a0041938b6e17444e992d91941055e2f684f7203206dc00284e50cba48cc62a40df81be055a01cc03911622a8201cc2c50072055e65a8a98807318945488a95058a1dc475d876b049e0e6401c80df152e13dc0028cdd01f21f1c9e2801308d6058c0ab950f0cb1037e3e3804f0ed628cc80889e70436132c96c82ad2802222c06f8193027112063ba878d00de5394240862510062a52240c78d00de53942408039951a00e42278bdd0009200e6828a9089031e3403794e50eea3aec027876b07322a540a089d71a0a32b45f08a910fde120436a86f92162001201cc0390fef0b1478047c590ba1dc23c6c78d000a2a5454c877110ba32f4a72478d953200e4a72877b99762a523baca9f0766147a3b9ccf71639019e0338b4e8ee3019c675444180ce11023b7c067119d1d5e03388c28e9f019c479474b80ce2322385c06729710e8603383a08943019c250429b80ce0a6a384c0672001048603381208e0f019cab8470180ce5312361c06726991afe03393708c87019c9a7462f80ce409a316c067278518ae03392d287bb019c1ee461580ce2a122fec067160517a603389d08b2f019c316457380ce2c522b2c0671565148e0338b1a8a3f019c590451780ce2b6225ac0670c5d12360338ae888fb019c54e446780ce29aa1e7c06710bd0dde0338774851f019c3b7419180ce2c3209dc0670ee10496033877281a3019c594409fa51643c413a406f8eee209c409809f1162064406881250276223442380390a3e001441383cf06ee2c145758679051e1dac027806e879f00a466b89b886ef0ddc5708e030bfa2b8a1bbc37715fa1cd436e887d19ae215c2098427084a12dc25f81bd176624344b08541023d0dde5158ed90d422ddc43e85f7084e109425f8517035707ac69b413b80ce00e428f8005104e2c0c59088c315d2019c4e88a2a824b04ec01c8005111a474c6168125160a2c3c3838aeb0bd22a1c2dc8cfd1762286c8d88fa5077a13cc21f4125a3a630b428f8777024a18545714125a3a6147c43e8425084e30b45e88879108e1eec36e81bd10ae24347fc811f8c7e19140d58fde81a30644458809f102600e40028777104e034424985230f2614d4254813b023e178c1bb86630cde19b472b89c10dba215c0928a7d133607d401b82aa824b204c04f88b10322034409d88270926148c3c98535023e00e43bb84a906ee395c00286630e6a178c36e88570a9a154c00e825b079e049401c80050cc62174501894f0672177c3f294610df10f3e01c800517621b742f186bf15a21ad427789af0ae50dde01c8005104e275433c83cf051e04963b58124823f00e4002811f0e0e11f208fc11f0072001476c847c823f00e4002888d0eee1cd436e887d084e1094616887900d61eec42e898d03ea123408f83a7006e1b0a09dc7930a6a184a068c067032222c404f88130072209c0688597027600e4002877723a60ddc61683e11f12029c3158467160a2c3c38394350daa1b742f1863f0c821bfc0ea84b488cf119c43e8c51279a2a546d985648c5700e400287770df22ec438083ce8b2f034401c8005013e22c40c88813111a209c2cb862b051e190c37c8bb10e0118ae0338b031642230c5358eaf19c5165e03380d1007222c42cb813b964204ec757887c8b2f034401c8005013e22c40c88813104e165c2f18bb10df21c04582870710ba18aa380c039000a178c44687770cc619bc3368e57022a42bc4e087350dba42ac7c481f5037a029c172898706c11be654f86631529165e0688039000a22c40c888130b2e013c31287930ed61be42bb89528df315648fa88628b2f19e46288a95062b00bc54740d18072001404f88b10322204c41383150b2e034407783cd02a2363c289840b03fa1be443e8679aa7a19e237cc0390cba1afc3078ed9095a2efa068c039000a204c458809f0322209c18a8597111a190c2f1828f0cc6395c4e08a630e6a1b741df885717661e9c42e8aab02060d1406883430def13cc1c1c3d7017a11441c146438c862c143838ec88c871ddc32189c115fa298c39a86dd0bc621f45e88879084e109455f87bb037a2ecc3d38f89121a25844c380a7029a0d84360c5410c89190e34f8ce313422da4532459780ce2c0c59088c31d5e165c6718a6a8b2f019c58183cd005e2b6218ac067007200142f6831516062c8458688c3150a3abc03389d10ac2165c86f8a530c8613cc67e464383ea25642f1846118a613047e445978f76379a2b0c5e31f4a190218ac039000a22343bb91d3185a0c542f18bb1079e198c337866d1cae29f436e83bd1336215c03581f5131a0d842b08349014e3e2455f436189e60d84104456185ca) (ReplayFast.packedGroup 6 0x15a6328947d000914b679b8d812a4e1952288c0430d0e222c307860b0a32107422785108a333cdc2bb8fa31cf21954aa4851903163692288c74f1129143e3128bea8a13010c276c5fd096332ec2b9442d908a024432a43eb88660f9a1f1c1d5039e0d721c5cfff028e2e4a0e9c6ef03a622c4383437b89e640620c9ca69027e2cac0e983bf19c6197c0c9430b81921df2135c65d1112546a0a5c69f0dbe178c42b85a906923ffc81584190295074e2b985230f3e06420c9cc2b16262c04585813f14d2178c67e87ab0f52075c0e9821f0db236fc48181eb0a0a03720b0d08f14c5041e2f18919123a09d4450861d2042041a0a1c5c7171a23543fa838a820b19840c940bb8f4a1e8c0ea830b03de29ca042c5c702c2564a02ec85510a61e2c1f58644807311f40428a970e6a02ec0378a9b00721fec27a8bfe807309ac42a8a95017601bc54d8085152e11f401c810510ea1ddc39a8db31352158c02e837b16ae559c37d8839095a16dc2b4842d091e1244463844707c6102c546851d1c521004201816f0cca05fc03b814316a235f42c4868f152110b62b481cf0da21b3c150863f127e1fb21bdc05d04d62a5405d806f1536021454b847d0072041443a87351b6626a42b187b30f6a0dec0ea81ef040a252c0e781d510aa0a8443294f7106e10b436886cf23410dee05d806f1536021454b87b50f661e741358a950072041443a89a90ac6123c248844707c6102c546851d1c5219940bf888b1afa3704548405d84d62a5405d806f1536021454b847d0e6a36cc4d4856306460c74192837b0f6620ac4178511266a2ffc0f684b1050626cc48e8345017a125402e44b1952a158c35286d886f70c9418e8323152a11f45ab86fb03ce084448c8275039e1a942b786d50cca1db2198c7fd0ff61cd4432827512ae02bc96287b510520caa135c0851b66406c2b1414986f604f642b85eb0bb6184439a837d048a0a944aa813d17461bfc3d985c309820754332912a827b0df41228c670c6504160428a97017601bc54d8a9f0f6211f439a8db31352158c68c8b570cc619a4336866f0df621ec4858425037a07d408284b1027a11e415288570166351209ec08508fa2a5c05d806f15362a7c3d88db316ae158c08ac1e7203504160fa8959019a1304004876c817702142b180bb153e16bc13540bb8ac6021408a88b1153211f454b87351b6626a454d8d1b18f64cd45ab81e32ace012c5178b990e663364108853d1232241c4918275054a092414c8149089a17ac1a28041020a02ea01cc03908f904563c6847c810b021409e8114862b1b9446f932e86231b944028bc0822b22c408a8a9e827b02140378a9908fa26a42b183e111622a7c3c6885d06222a2c3d687af152a1be443e8427118a04f40f7890d062a215423c913f048a0df4229847f05421a8436a431599a23bcc1a28419023d0c4654f856304d71be443c4085810a2a520d6c70d0e261d944fd408b9ac2158a01ac5c7217e20c441b831d006a13b404586a5050623740d6851103ae3d24abf41ad8db64a3c0c9c6650cad00d62e38837063a538485f850f0a123d248c38c150db61a9435086650069058628886da8117171c36c8f0b0a2102162b1831508fa055c54d81931352158c296804502c2165c5388325058a178c135808b19fa423c11e8723217e33641678085062219940d683308b2f158c376804f0eca295c0eb82c519fa547c36c41618a5a01142b1847d02ae05840278a5703ae04a40628597187a1974511452d8ac61bb443581610eca0b1467e848309ca2a4429686250b6e31ac52b4161832611f454d815709fe1bbc4d4856314e20c941628cfd211e2ec427988a90c4a295c0eb92e513fe1e9c67181d301fa1b647fd87e302c2198c603851c9153178c1628a910b2e197c9788e8d0bee46c459d811d113f3ee477d486b8ac6064c23e8a9b0dda21ac53882c519fa139429585b70aea363485f86d31d1a1e7468d86f911ae2a42435c5630eca405c299857f1f56120c54846ed895a135c54885db0cbe17da375c6ed0dd6331c66b886b211202ac38b456da052004a1d5c6e70f7d042e08583aa84a3178c12887ad1bcd0e8e5988565074618521eac8330ada20da0b3c85102cd017e34f83d48097017c02540a186720282000c33d0001226e12a92f290c30aec43047a184aa4e6a08fc855023d1b1642989ae8d2b01d473e45df9f12177a001c7a1000518c63188694803718c400d41698c6205a22aec6310ab91566318855882d718c40b546598c621b12002c6590009194632880048cab1954002416582ca00120adc15b00091a1634280048d131a24002468d8d1a0012325c64b000905760ae800482c7058c00246878d0e00122a5c54b00091a2e34580048aab155400245478a8e00122abc5570009153e2a780048a4b009c5a0416790a6059a1eac65f14750a2601283d4822319a44e3409d8676027202ec6dd0221012e02e85248047008c025400180020a2202cc05906b111be1ed846e9107214c45a43338666148a2e9c2550ba5220643a905690ff0ecc6224877982e0642156c75f055905de69c817690e315a4630486b8bb629721d2c3a51809218e39a8ba290bf00945004859980622023e5c0270f951df6014877c8edb009c3b6482d80ea54ea38bc0290e2d09061e382408333009c0cc4287878a)) (q (ReplayFast.packedGroup 6 0x746e08691111225c430a844119160b5c36e839f19e5007607785fd003a00341ba8517033700bc2b1401d9822222c899807101de0544645822d003a453c307415987420f0c2c04137886635c40aa91330faa1f4c18181dd01e20f740cd8d670432056409b860f099212d21d0c3650aca22c43e385fd00860e842fe8d7110d50fae3e382a711123704129862b003e1c2a1b2c365008622c405b831b032217f42888dc108720fac07788a9088214543128c8b0c1a07f425687028a2b148c30a83250882323c28b451186ca010c458831b0ae620941f580ef0a220dd434a80768a2322c43c6852287d70d9402183c38bfa158c2b2916508cd0e86939868686db07f4645427981de47cc307914f003a09e4116953686cb159422a8588863734e40bb858701e22f34aa4888b09b2239a140c7d71a7255240bb888b00e601d41b28e96821b0c6c42e810c84e70efc532410d821a0a020e9ca63179629ba0b5c41525850436086816b072a074c039831b04e62fc42c0428187320c6c086816b072a074c34783a1050201cc0ef83c3088e0db41cb94bb049a021c28880730a96151400d8659038e004a1b6c0731b3a0db42b48547038619521e1c3bf14c62f84537436d877e0a1e52d802114dd0a063478053096a1afc47584d9049a0864143828110920a3a0b5c1d30d1e01cc18d839916f603bc1f583e706da08643078577099a500406181b3027209bc1cb885d285a4e8c0b58ced0ca10db6086831b07d60db445883bb077a29f47718a7487770ef4544437589a618221b6c7a50635074e086831b073200341f3836b06d203c403b82230729043618d81d307320dd407c83bb16f60f9c171810d24fa0e5c42e84470a2a010a086c3bb01de0c6c1f38b7b05c6370421d800d07d604740e9837501f20dcc1a6825b182208641e1860f128a133447c80a7018604340ce816b0ac60db21ddc31b0732119c1dd86151b0e20c4006807701e20daa1d0c3a1106f12d430548318636119c1dd86151b0e3704418888b00e62fc43d248318866107418d885d105f010c2cbc44f0a2b2f842fe41d383a6119c1dd86150c76089caaa80f11d2a00321bac31b06ea165c30a83bb08ce2dec07783e70c4a0b8c0068dc10a29165e1ba831b0732361c6e0885d00860e8407880770ea216043ee88f504e6153c2cb451191ea16021d0c36b0c1e134c006437586362174021875106db0e641b680ef08ce0eec30a80ef0d0e12d435f8fa30ad20014ac681371ae10db6343839906d6183c219800d1f4616140028651037e16042d987930a210c6e18d836d1142010a1b6c31b06da20c469e8562863709541cc882f106e0c6a1b6c255074603bc4548dc10c1e22b400684cd01f20e641b6821901860514205882f0aca0e8420e837507e122b671c8254915310e44a6431b84aa0e8c41883cd074e0c6c55b48a184aa0e6441788370732095441785fd10d7438420e4837874e2aac8708aa290631d5c1d38996905f10cc86b47198e322d1c592482b836249721d7cad5111a272457f8581104e0eba2ddc4510b751da634f87688feb2bfc4f08afc8e8b343c2b946838d06087c4bb455d8af21572253c23f0e8a47e4998826904ce141418f84a6853f1d7c14f47eda5e22c123f1cae31c061bf229fc78b0f0a202429f47af8a9e1e623bdc15d0e7e3a440b2473f8aae1e4a293cde10a4e1b9c17245279bc21c9c39282470a4d17362e687928e231e4c9f485cd8a9e01da166c6fb0e061b8c166876c8b2b147c6f385fc8763153c328439f8fde4a920dccd4d258a081c1079567037105d60ae800481cf1cfc39d8614809b0ec42e6839f02ea288c1188bcd01ce124c26b87650e2207f459b80c50b2a096c3bd84ff06b630ac19c833d067e0b9c46d804d0ba61e9642e858087631d9426b8b3702ae16543b284d7166e11f41d884668ef700e454c877b15410e7e3d2839f0af51e963b28b38873f158c2f1839f007216543d287e310ba1eba3f1c3391de6299c08187b387be215a3d7ca4b115a34cc7d5439f807216543d98467073e21743d747b380722174a5745958eca16523d7c7651496481a3d6c5e31de51e962b18b170bc63bcc3d1c339141d1e3665285168db70a9437641db83b6030a325c1650ca916860a284068b070f1c5b94277a3a209da2add4a308be137a0b9c5db0c7e422429e84c302e626aa05bc5730dca13b40218563016e406a274c36b06de089c1ee44a787c61b6a15cc64b02ca222c4df92d880931d7c6d5804902ba0594253870d055a160c32840498ebe19540a0868d0d16129c2ad82b900ee1684197804885ef0bdc274474f89a21c32391c55f0e463d2a39cc40b0846222c28f46758bc21b1a314c68d0ce9184e2c3843309630dac1b494a300f902de05b885d0a11084e258804283a718a410940b7816e12340e981910ae615941d0833906860d1423e85870a3e1ebc02d851f0bfa17a42b187571af610643094723851a4b64200470786721be642e8564816f17f43ab84ed0086158c32f88550ae6190431f91b10b7214f405b885d074102de05b85e907c2053442e8911006e1592376c7a50f4606f2367c5350ca119d6345807680fb101c184807c8c674a2c5f382a08b8f0a8449f86df172231dc004849d13ba2fb439c89b28b6f19d450441d383a614222cbc043083a113c2c4c6c70ae5) (ReplayFast.packedGroup 6 0x11d408386871b821a44347858101262f7495e4107803e304400dc01b10ba041a09bc5d50aea20743cb4107820e0294343865d0b020b542f186b3224618fc3f7853521e9006e0838d391b82006c1e14117a2ca296a022c6dd0279006e0528107110a0a9c34881df1a721a3c6e08687003e0074086834d018a180404381371162169c10b801b022e30ac44d894f05c21e8415b86dd0f2612a473180450ba6064e1a0813d889204f209bc0a5020e221415382a3010d041e083885d020e029489980f111161f1c3ce8ff7003e0074086813703ba1dfc3078a4b095a0dbc0fe80d105021c0c4e28a650e92040c27841078a22029600f801d021a084c2b188b10636029407783e70c4a0f3464581fd020e19746e082bd043a4d8430684ad0992029c3fa84410dfe27145848aad161629fc96685e318261a7c13389930c7e08dc20c410781de0dd4773888a814b084c42e80a504260c6c458801f04b2222c30784d307861fa2052c21310ba084c0838dc1057a031418d88b10ac6007c27f810d069a17b43ec936101a230ac44d824f0056064c37e86fb050a07f4052825b0c550a1617088cb0fe21312052cdc1057a197407885ed071e029404341938f3e064a052c563069a1bf437d8285088e11c426e81690422101c48f828d12ba02943c54285880608660a28c12820f041c4454149961629fc6b9929c820f084c42e82130f3a031418d88b1020e0f74220889b26c23fba083c213003e007418d87d9116213fc08685ed04b603143ce8563069a4d8406884b311361bf4127802b020e0b843d08b6706820522083c563018a4d84068879d0966093c01586fb069a086422387e509ba162c6338211123e2574052878b0f060be4083424f94c62c0480d83a51cbe0d1420b42198f3a03141a691eb08060a3416d81451042157c10c802b0f16304c31b8cd1049d00ae0158a66849f19943b682c7118e1b440eb883914d1086657f8ea51601084e00f821901de0f9c31281511916084c91e81fd050a1a1c30684ad08ea2f741274475888e47ac3c342858432304400f421984321a1c32e82d5051e09e2127cb191622093c9a84219850a0864109801d11161e741e7836f06d607f41e2860f095a4d848e98281073e1bf434f954a8433007c1428213003a222c047860f0f3a12b4264836f03fa0fac0ae815b04324d848e9839f0dfa3e821f5c0051e6e19521b6c0bd06f90a16142865d0d0e0b5413c82850cba1a1c14782d5960e350c537428f8bc62f74359914a850b03c40474279a8e253bc5ee408f8b022fc444540538ad214b4303401f84f2023c4588dc1003e03bc45483e70d0e197402994631dfa354c84e405384f237040478053042f055440f8a20803f023c42e8285003e023e13c8dc100a60af469c868f0d221a1c32e810d0b02023c07783e701261e1c5ee8b0713b22b745888ab715961a7c2f1954106823c2c7ff81672035024e71482a9105a085c04981690ab205aa047c05304f2023c6e087d51a7212d43068fa31faa48541b7408f80a609e46e086910b021f541538087051e023c8f386870cba04a434f84fb090a12aa151c6870cb237043488581051e077c69c83eb022e11d400d81c6851f105474792a50aa60a8c0094129960e498c568405384f234e409488b100a603bc6e088a907ce1a3c2eb81210d221a1c32e828f05aa3bf46a9946285ab20b46f187e508e2228c45281690aba357c2da428f95fe2bf459586df06da1bf2029c12910ba014c142c2791a7209661e18dc08293052464d40538252007e42e82791162014c343865d003e0b844a7869f0979007e4588d390d223704343838f22ce007c043862b051e096414282d5080e47ac1a5c47102d104a613c8d391b821a1c32e812901de0f9c1a5878709272f7458c8b11156e2b2c2f18b8e869720b46f18145088e2f746098b0683432254583412984f234e46e08129057a1a1c32e810d18560dcc1a6841b0a2a1a7c36a85e3211e4cec0d0911b0ac218fc3208539069605c410f85a9239904a613c8d391b8204a41e1c36f043a1512094c10d003a09e43438d390786031413c810d003a1a1c69c865d071e021c2498bd3025235a4425412998561a8c35286a10a362c445378ab703ae34dc091812901f6141405e8db48a8b15141b74297852e2c1a2a2c2230e15106e5ca89ec84f31afc20d8ff711161e7400e82790ac612b414092c50a2b00bc569451191161f1c2c0441b84f2217413c888b11620c6c2b1801d083603bc35f85851dcd106e3ce8837018a226c20d8439895a1afa20dc1210fea39c434f8d1687ef1a8ca3842e185c22b1213cc213111616045f880f1106e1f7c13c42978f0e106c4e08afd15fe2afc55586df068239bc5dd88570d721adc31e880b07ee0a0c14b847888371e1c5e543c398560e8455b8b1114de2b745658b191b5e1d341a0841b183e0c441228ef308f20a0a1d0c78717962e548d7439fa58a2c421b2c6a31ad10a069628afc84270a042c0401d803a084c219836486eb03bc1ba436590ba0c0e417841c85af183c7d192148427007410987a507ce119c45887c70bfa010c44581d70cba3504343422d801a10cc3f084d911ce183a109c573003a1d5c109852310ba334c02142138bfa22c410941dda26603c41b7836b04320f720acc54f0ad100761d08365063606442b2858102b2))) (q (q (ReplayFast.packedGroup 6 0x2c4458386df0d3e178c80d833d067e304c31f86d502e21062095c0910d0e370421a80c38cba0a3a048c581003602443e3888b25b210dc083865901860496583810d805e2b72061c10717ba448c22387ef1d5a0494086860b0c1e12d47d1857d28e60abc1fe84f9018616d42b6410d9d5a038c08641258a9a1e4a086c4b5031e3db493890870c0e071c7d1857d28e60abc27c8468820f153c00280df8ef6058c20a40918a12006c0ab80911542276458c8b11160e2b7436f874d1046041c34f8f0b211e178c80d902b016642ac17281f508423bb406f410781222c6400d8aa102ae2c4456e874d10461b7c58389d90bda0434047840b25b2157c06f80c50c16183c25a8fa3023a1944000869d20563bb47dc871a81bf2c44016835919c2215419c8c5309de2ecc35583208123006c43a809122462f7444780df0c1e12b4083888b25b2157c09c4107895a1e7420d851526c2362c40186fa81bf006c048810701da023c205811d018a055c5ee9123111e050c1b980de820f031400d815701222f742239123111e0bfc3f7858107c221d425a8f6d0c0e12b4201840908164b6421b88870abe13342be8d75108a029c180884f0e62106c28a9361020e380437f86fb041e0ebc1ac877910aa12ea048c581021a2fc404792d90256183c2568fa307d64b5c2be865107f60ff40b181650d3a02442d98d69024a04f40fe851326c24e02092c30f024a213a09ec24d03f504ae086808f25b2157c205801b10ea04ac2568fa30ca21a7409cc51326c2055c9be86ff11221bec1678e49196a0eba095c139023a181c0958133027a0dcc8898447072e08d40a580df9122310c06f8d8a8297567c9ab888f10064a0a09ec11d018a055c09e8143988e225444890f110121f441ac885506720cfc22c87590c3904f61628653132d04e625a8f6d07d6181a086c15d07d6183c30380ed096900860108a8c820f498c54741058d663c0207ec1950316183c7d18004818f222c21b92d91eda180c843886f19721524009846b038d02ee287892f25b502d67d18798814b1f445ee40938c1601c67b68071032a10d46ba80c680e344cc3648071018d015619c901a80a706540c583eb0c1d007617b8b988037015442e801b001a1a3c116805306ea01544588121086600741658563016a11240178aa4803b043400d840b003a0034347822d00a60dd402a88b10866024c3e985630abe029467e93672642158c34f85e301de1afc7d192151a7e28a205ac5630d3e26c45628aa30c422ae2052c5e30912270457e8abf16022aac19183411696215c1f8814702cd024e1ba80b50e92024c05240b586ea122c2b1855f0bc6021c34f80b50ac6178c8f98a4b0682431a05ac1cf024226c45628ac315822ae427e80bb0285021e57e8abf15562e3c57f405580360034347805306ea03bc1168433010e2dec02a87d305ad0156086801d00360034347822d00a60dd40438b7b03fa157c2198055016a03e434f85e307ee4d9207ccb07089e2afa05acbdd13b22c445658add16322c1c0a5874d0dbe526a02ac053010e0f1c5bd801b001a1a3c1ba80ef045a10ec2198581020a183c3ee851907d619440d98d9d012236e409c839704de0152043c01b001a1a3c116855f0866102c0868787010e160405a8bdd091227645888ab715962c1c1a08b4b07de178c34f838b10ae0afc0b340b58fa61a3c2a78651000a06fc20a8792810f006c2198787001a1a3c116849300360034347805301de08b42af8433081604342c081050c1e1f7428c86510d3a1e1c0d08e7513b22adc05a8aca80a7014c42e80868163079c3b64087810e006c006813d09fe1a3c116855f0866102c0868107050e03e43bb80b10b022b2c583882708963d4c2f1869f03ae36fc50886d881f309e45888acb1632160458386df0bc623d434f88570a6a0fa432340878036003409e84d300a61a3c116843308160074086860f018a0d8c2b4854f0a96021c0f08159088e30ac0b08b1114de2b2c58c8b0708963d4c0eb8735024603e407e839707ae08d4a6e4161889e0e320acc48b26761b1c9868a6e827b006c006868f0abe10cc205810d096a23ac0f0810502b21ddc0838287027a02c689180b10b3a38520acc1e1020e0a1c13c813d95962b74583844b0d3e33f4847902b09d62162083c28717ba4c3424541058d1e007c0ac860a8163116422b844f054224fc3a880fd0f21014e00d800d0d1e08b42af84330816007408680530ac622c408382cb2ad202940eb8c2b092202c44cb8ce30bc61e9c6df8104820f041c4a78c2b0912122c19181d7039e0754a978a5902c2059c39785e31e11041e9df8b008163112408b40a5a96e2b12049c9f1087231fa029c01b08661e1c205801d021a014c0528093160d02963c38bcb1cea2f9c16e8c2b15562afc35c8ef50682372405886110179014e02985810036003421987870d1e102c00e810d0a9e1944002869d037e05140b5828d293e024c74294b50915014e00d84330f0e0034347822d0816007402982971bb6074a029c10d003a006c219800d0abe102c615878717a6014c049cddb14dd014e6b488930d5e0e1c244848b03aa08aa00fc0530c15006e00f80a5003603bc1f3862506de054404981070cba370410e860d0992158c10b909d211e03e410c80c28127006c0a880a501de05dc1b7923d07ce) (ReplayFast.packedGroup 6 0x28cc02983eb163201dc0a2831506220af41fa828303ca4612049c01b0042031c343801f0b021f5c445840b0232055c5dc809308c63a1455c90f10e82371c2778c5320a240ac42885e7101a19fc39587591286216208cc01b018e007c2c087d70d0e222c6dd802102ae2c1cad08abf00f60f94268945d1d0a37e434e818b0ca9031e00f85810fae4ccc08c85810036007c090869f025604343eb88952246031cae984470fde10d496c84371d2e38bc3af94a682571a7c0958cbd021904ae6b08ad482530cf41b3412182520466010801f0b021f5c00d81570d0e02ee445840b25b213645c040218042006c3fb4021803e160400d87d7152a02ec01780208177007c2c0801b0fae04cc7248a9916d600869998a8e803f008442e801e804302ec00f80210322158c36e85e30e95038e22590748177008400d801f0072158c2f6815701762bf4560833b081a0d6442e80e2820b07a408c800b05ce0c944c2886510660f543e140ed85ce0a940c48e8a81c72b04632833b138a1d2455680e116b2010444140e1881a0cec308885718ca0d649fd83ef0bd618f40a3863903ca338c18289031e7902ee00f885d0175036e0ea8cb08177008400d8da3003e158c2f18ec2815f2aac1658bb10eb501c636f91808043007c00d87c50bda006c00f80391162008427f8071015e064406887570df2006c01c85fd0e0e158c67e801b007222c436e856309ca349c2338625125e3c6405d8d010c2a3704348868f111207f402782a9026e0ba4298852b04f6181487b40af832203442b185e30a4615cc3a284f31de615cc29187f1016e1b742f48339067a0cfc2b282a508da255473887230981029636a86d3115617141f1409f8c3613cc198882b039e3062038c01b003e00e40ab80af0ac6423c45880d1185a01c442e8bb10bc62ab49bc913f22ee042412f862310ad01c600f801b01b600e4010809f015e13fc070885d0ac6178c76180390ac60ce40528a4b0c1602ec03840e1803e158c2f1801b007222c40688c2d0bda4d8442b833910ba03445578c4b0371036e00d801f0ac6027c01c8021015e023c4588b0b139a158c2f1861b09fe0f842f690ab01a21b742798857067e06bc1528661037a083c4f140af8ac62bf436e901b06720aaa04fc01b003e158c34f80390ac62bf436e901b067221744cb408b805e17f2010c01f0042027c0458ad2813f006c00f8021007221742b185e329ae024619c8ec2811f07543328c3c8043007c2b1869f003e22c4090856315fa2b442f184ef1a8a1b7442e9091132d007e010808f003e2c4400d811309022a84565840d06b2031402183ed18ca160441393f304b62c1c06d8f55081a27642f688750d0e182c3128a6f03ae3df46368091234e112c3538b3c803f007c047812a803f006c0ab808f003e04145ee9123177251a407c82ff192633f42f1814a803f006c0ab808f0d0e024c7808bb90042007c43a8895112239d4a3480f90fde0dcc34b87350dba1f1c39f88910ff2225487884ff0bda116436b809f0506047431289091f76182c16481e101c5007e34384ff003617b443a801f2882189404988951122334c07c8809013f3a1404f8a5b12d625d40eb8ffb01c1024e34e82c529ce3fc432a408f8036024c5888581160e2a8401084ff0bda03b42f18cfd0d3e02bc58c8bb109e61b7400d8581104e010c58389d9154213fc8558857014a0cfc04782e714de25b40eb80b5164d02be0218cfd0bc6209c58889d90dbe42ac42b833f0e6a2ec4279882305ce0a944b68955065602bc2e587a9073d03b60218b0713b2006c55085ed10ea1a1c098808f14de075c09e84472af203b471e40c7912a111c1e540a58cba3704444864105521682049c1430036008432c8bdd2246056405281630272160404780930f8e222c96c843709a617440ef80c70c1d058e0b182ff0bc63854415871d1a06234485582c882cb001c24e84ba82c732ec54c40a580362f7489182ff111e029440a93470bc63854415814a82b3448c17f89c115fa2a5464985e31c2a052e85586dd0591050e0108131199604f2076c41f0121023e312850f0c164b64076808e827b04cc343801b027a4b6421b84d30a1e183c7b68d75085904f6343808f02ba100a099c6870b021f1c445810725b104c6343801b0d3a19540ae808f086a4b642698b7c824b3a1420e40fd85f61dba04ec9d9091e139c04e81bc816b19848cf409d907609d4177876e81231b547fd86828043006c2c08091013a0084550848102262b2c5888b07081a036c6d04021812204ac2c080b50f8e0274048801b02ae00845dc912317ba542ca3482ff111e03e478584e301b60d5c1ad840b02fe222c32e8dc11eb630fc15e835c816b024413c809d8122006c34380b5024a2a8402189d90902044c5658b1916222c1c56e840d0dbe1d347a9932910ae0d6442684ad1f46179c63286fb0ca2081c3d4869d1dda027205ac6870122160400d87c71116102c07e843d1b4a0b6417180b50c1e181c06284b5026204cc5b6883d0516032c725841d151a055c1af412581220494095c597083904960488687003e12d42c081250c1e3e8ca3d8650824b006c0ab8687003e180c0768bf128e21a1c16294e7067601ea048c0910d0e04ac09281398d0e370421a8bdd088e0972095c0911b820af4343865d003604ac55089d91632)) (q (ReplayFast.packedGroup 6 0x12b414984e50ed6013c659410182ca027458c801b15da2c4439a8c8d069a2c1c8d886df13b2211c42b8cdd016605c456581950b52073c080818b033d05c600d8aed203213cc66e80b3160e08bc5888735191a0d348d889d90b0221d41f0817914de066c544859902e210fa0bcc01b15da43940808178833b0f2442b833f0efa17ec1a99350813b059404e8b18833710cc1e893c125ee0da4075868b1efd062e3d588c71745027600d8aed16221cd46468b070dbe276442388570d5608bc0c4819502f2055c16288f701fa208c43386cd013905e6565801b15da2c1c117858110ea0d340c583bb077e05e453741958dbe1cd40c4822f10ae0d241a3818f22a20bf41908759054216641dc85a4831f13cc1eb82e5052a201c4b28c7683172c4439a8c8d13b203f452a91370a3a06f418a82748313215c362919d19a227e20bcc3d104d64bda0bbc53b0b960364482897282d717e4516908882cb0594aa5816500361604413936126b635a40b58cb521e20dcca1885d9045e339c763816c82e31474093416da516215c50980b30db2075c3ac416b996a2bfa0b2c6b302c904ce646813282cb1aa40b2416783e201fc2e3892d127e24a417a859902d9059657f8afd0dbe006c43486bb0d7a2e5439a872510ae2eec9c786c71a9e490c0f681f10b8e26cc49685990531058e081925282b31a2c1d840c788b2115c063414ba79656aa0a3c7cd0f2a1e4c4fd940d1fd9050e40a89a8827b46c40de8671200903f6415895105fe03f209cc33b081a4214632413785060a84855873507da09b41908165025104ce41181bc8263176c33595a4825b10341db412b8a7a1282090caed156e2c6456585db07510466219955480571074130802a821f2b2c05c8a33021e2a82076c3392a12184437482e502120f7a071ca35154d0386247928d091501ee2c785912031018e13a80c700c601ea06dc11322b9008e5a8802300ea5522063c2a104ea07bc2e184bf1a5902ee5ad912310021ffc150893f05061b742ec90ab10ae0b2409484b709461bec2b38542803b23dc00e401f886646441b483d1003d01ee4b5807a81530e9c6d740938dba3b4427789f48117176c50d87eb0ece122c33581790bf101ee2e185c90cae20e2011cb510b9900861048128803b334c8b987f3247606c400e401f88be528c861401b8036007c0108023116201ec26b808b0f9a06b4a23408b8a4602dc2b9804d007a185203dc0210046145c04585628047007c01185510b01008e0108023060500ae3808614804700842fe8023026600bc28b40238042010c27680218036008401c888d02ae007c011802b09ae22c403d87cd1fda08c40d6829b03fa1e543f7881f033a2ee46328abf158a29d4192929d217e099c2df823d047e25444cf407b803e006c0ab80210ac600e4011802b1162024c03d804d09ae1bbc5dc80a9067610346328359018a183431288611e2a1fc439d8b670dca3bcc06089430bd603b2054cac314ea1eb43f8873b011e00f419e833f04121b6a049cb13158a0cec3d6407bab42014e3d68afe8057008c00d80210072055c03d802b00a62ee42b180931905014e01c85630676320a015c07b00560084037805280f700ac010806f0046006c01c856302ae568455f8ad1160210341ac8a4d01c618444e085e320361efc6a28bb10dd202a442c87588057008c00d80210072055c015807b1772209c2b194ff0676024e2068a4d01c60d6434f85e319fa3ee442b86e907ad01ee00d8021004600ac01c856302ae17b445889cd158a2c4c56b87410676103437283590c22215c07085eb089a112c6328311054201fc47f82e71276036c10181ff234d014e0cd8ad6805700e42b181571382568455f8ad107b62bfc20686e510ae18442f58c65149a0c4418a82a105ce078ca67827e8047006c010803902ae007c063802b0126007c01088b100a6013427f83e1003600e42b181570dde21d403d865d1b820af434f85e3011e55045d886d30176171401189c9150245844c087fd2539008e34f86d30b8a1cec67e84f31762550404786e5004615844d28728817727345898b5503d5008e19287550d3e423c0478c3d18261b4c6718ecf0b8a2434011407b803e135c00d80210072055c03d8fab06722174525402b8126007c0108053003600e444284d70ac63eac3078625018a21743ec83390f5a00aa049c01f004222c4029804d1602397c57f8a7d0dca290c1554053803e006c01081570232006c00f81570042024c02988b10072158c09089b515ae2b540c38d6f0dca02ec060865d0d3e023c5d882092a821b4c2b085c50e510486010819b0125014e45883e103361e744da8ad715aa061c6b786e5025a1714060805316cd024e010801b02ae007c04981198072031e063824b1b81031e3e680ba812700844588b011cbe11ba029c79d179a1e140b782f5124606f2010c01f0b021f5c99980c70042007c2c087d7104e006c0ab85ed00a6024c4ec8b0715ba2b2c9f981130e82103412d875f1b560d643a780a70c22319452681fd14662c64779831506220a0c03f890105ca24ec06d8203064e1242049c01b003e024c6558c828127055cad08abf081a0f943af835704f207f45194053818e008400f85810fae006c0ab86ef0d0e222c2058dbb0232024c56e8acb27e6044c3a08c651eaa096c3af807b03fa) (ReplayFast.packedGroup 6 0x160404e814f15960d340968119089a112c03091b1004619740e781c70da6164c5ff40238f8e55240ce854f037e1f1c0114061829e2b2c225844d069a2c443ba86dd0eee209c43a869d033a1974346868b00ee0af40b88bff0b3607c413a81c7128225ac03081d50f82316404c41718b3e1772096c07316221604007809d0dba0eec1df817114de1a740cf824082332bb4588814f1596063c52a8119025a19744448ce314de0f1c672836a825b2c444ec87c70eee209c43a95490abe153c37992c5095a554c149411996221dd452a814f1596063c1a689d90f8e1ddc41388750d3a04b43b78bff0b36067435581c7047a090c08c412d8d3a1fbc39f81a10cba1a34345888900ee04b4179848f03ae29bc1e3839306d104b62cf834d0d5606e2039c581001e02740a7801b025a113c07c946908ae11644d88abb00e6055c54681af82961b7439a86d711ee06bc14181b3076901ce0a7844f1576113c0a7845908ae539c8d88072839f46c432e954f038d01ce36e8735069a1f1c36b88910fde071c011d54900e6008a0e3c65d0d1a1a2c9d081b8825b2f8409641bf882a06fc00241b984ea23f410d87350dba0cd40de8c7d233e373a0cfc68b033b1f1c0d0412d833a027457e801b0b02003c0a78abf0f8e22546a7819f02ae04b454a419f912a1a740d0868d0d16222403b819f07320ef41b4822314f9067e36e8a55033e21a442b419f86920d1c0cf41a182b255220cfc8551382197413585a5078e298a0cec01b17c22b820a7c7c701be053c0bac68b020d053e43792d90806101c23582a9002601dc2aa868d02e904e60ac865501431a3403b409d801e1ddc2c08827003621d404e89d915da2c1c5888ab70eea0e9c36e80a10f0e2b2c52a869b13ee09140c7814f023304647638138831f0754208848a82731db4379886282331b741e485f112fe218c37f84bf0f8102864ec806d15420e9c19c913f0141027600787770036067c0d08787013a055c08c8da3028646bc9458be7101e0a840c7892d033a04e442b8a8b0a520df20d7c6dd0e6a380447b885707a60a820d0c00f0b02006c0cf815702860684945883f035e115c22a87d11c020a0c1508aad02961cd436e88f707a60ed442b81b3841e356c09441af8f8e224c44a87ef0d3a1cfc7c4864b0d1a1c420d0cae115fa2aac8cd8a94833f1604007806d1cea006c2c0800f00da02743548118833b1b7438f80a91559063e5518ac113620e9c36e8465112a1ab4357863314aa0a0c1dc816110ae14a4890416190aa45d401b411995fa2aac55f8341231d02765708aa718762aea036c7c701be10cc6b884070d1a1a2ca2f40498ce201b2007c5090092003c04e801b023205845768b19160e197c2ed8acb0bf216e406286e51de63b4c08983490c762a243a193310d3e338c31f8fff01b214ec51e4161823209e4007412195c232ac55d41198242003c00d8aed160e197c2ed8b1913b201241f0809d1de616e408c8aa10d3e176c31f816b0a7a04a448841198bb6197c2fc80c50b722c6477989d907c20dcc08c84332a364644544807d078e1d0c0a28a6f2662422432285b710b61a8418f8951207504861f0800f024205840bcc65f0d460ffc649890f02d7176c0b54161801e2e548914121801e006c57089df1aa10126007801b00920e8409040db95c22a9c2908aba8093003c0248b1915fe49cc5574049813a003c2c087d70dde006c02489d915da2c1c55b85db0cbe0e9c66885f70bf21b9477984ad018a467419c8aa1086635c414f919100fa063454481fd028a18c4322855f0a7a14ec25387168093003c1b28bae801f003c58c944107c2036c0078aff00362b9458c89c90b0202743eb86a902c2055c54c9019236213d427984ef15aa43c4093804905420a0c540892d0252289c14e8d9f076905866b8865d0d16338c2c18a6681b7003c5a98afe801f1b940b083cf06e605e404e85810036211c0ce8acb001e0c1c06d400f960e27642c087d707762a248ae874306920d1c998800f024e0f5c80c400f8d561a9c0c7861f0eb216dc3b1840f001d06760b08179079e2c1c4ec83730b0202743eb819d02ae2a840a5822f033e406467384f315ba012454487432662049c15082830252289c1dc81ef0ade335a093d541207e049a024c75d0fae36ac024931b057233b42d985cf0b56213c002832f0c51067e117814b07c2276434e86ab00922a243a1933112a2457419e833f05920ed48a8841f1bb61d620cec19d0b0105860bc809d0b02067c0b08cb517ae1a7416280490d8e490c0d886a922ba29f419e8743059227720cfc3cf033e05860b086c6833f160404e87d7003635c4346868b0b0601dc30982290f12111c36340498fae01220cec7d71ae21974346868b00ee08a47ae893c82f3006c5768cbb15c105de4ad85ca82cb010c35186c311290276284801b02ca2bb45838b1116321b7c4ec8581013a176c32f88171436215c2fc817702ae2a840a5817882ef02b4583865f0bb6209c1a6819b2362338c31f81770da5066e34f8b06832b07540bf80990922122c4b582f104e904063d588c70df9027600d816515da2c1c5888b1913b202748d8810102ae2a840bcc735026704cc41186df11ee0672080c09d02ca2c4458c86df020205c600d8aed162216041cc83bb077e0e9c5378ab704821cd442384db2032)))) (q (q (q (ReplayFast.packedGroup 6 0x26e4000843323220da40078d710cba46a44b180750abe15fc0428acd0ab60f44a9b812f027614ca007c01b15ca11dc00f93b714f1003658089cd15ce2c4c55885db0cbe1b7c9788b7719a2467442b8a1b0bee058425b896f060a026448188968003006c2c0800f001a01b400085fd091a010c01881910d4632ac20e87c7112222543f7844700e60252018c04308fa17f42f480a107c2197c3518c931ec200c2000c06d001a160400787c7003600045768b070bb6197c2fb84ad007e0274386403f95da2c1c55085db0cbe17dc97880cf0b722764588864f18ca066c018c5db0bee12dc85588bb02d5000600d806d007e00342c0800f0f8e21d400080310d462f2c44884470fde01cc04a8091024102562ef864c80e7279c717875f028d00c60078875003616043e3800d007e01b400089c115c22a5464985db026200c47b085f7095a1c343ae875f15a229f484a924316ba12bc2864031801e01b42c087c7003619747fb8031112222543f780f921ea1e5496c8577035a0252018c6b3001900060ab80730d462f2c6498cab02f22a4457180011eb6338c36a8a1503aa11fc48788ff0dba00c442a8f3d06b100c63208a5110ad0006655817915c62a444dc86a30cca198401888550c7218dc1f681f703de00046208a14806319843328cab02f22b8c54889b919261a8c8788bcb06e6380c84a83ff10ae23fc0f7833f0062107c09b831f2ac901ce4e08ae1152a2bf464985db215601cc7b085f90bee193c25b8c6505ca2444359816a80e72a54039844f27f618d4742407395c2055c50d8a950262176c64989c106e6209c35990f1112a42541ff81ef026e083c01885f5108101b6006806d008617f403980a199561072036c00d001e160400d806d15da2c1c2ed865f01420eec1df8c2114de2c445bb8add009e1dac24140a1801a006c0368aed160e197c2ed8581001e1f1c2fb84ad01421c343ae810c8143003400d806d15da2c1c32f85db0bee4bc44ec834d001e1ddc2c08b111d8e12dc0398acb0b52028431f90890da616342a080ab1491028632f85db0bee12dc7638b770b724bc44ec88270d42065436e885704ee02b447e896b23320362039c01b00da00345768b0725e2031432f803f08660dac1e382d480db00342c0800f0f8e006c0368091001a01cc07c8bdc80e7003c00685810f8e10cc0618d7080db2b845e58cab088e2aec6b88bdb0cba086201fc06d001e00fc0068581003601cc5768b070bb6197c2fb84ad202202763ae875f107a051a039c06d001a006c07185db00e60246655817880e72aac54a845506723134449871f10ad01b6006806d0b02003c01f8c21074600343bb8827003601cc5768b07156e2a242ed865f0bee16e42568fed202207f4398875d047e2b7413482670a06141c18c872d02e21b4a039c073001a1604007803f18420f8479188950d464272039c00d0036038c0398179155501ce00d800d0b02003c01f8c210746038c5d685db19261f1c22a927317ce2afc53e8d71255a47fc32e837d24a61d0c92185f710a60d14848806185421254173403f801a1604007801b10ea01cc01f806115da2c4455b85db065101861f0806101b61a8c2ed84c680e71dc43bb882700e627645768b0716222adc55085db25e2197c3ba833901ae033c02c85f70886107c25f86f3037a15ac37e407380c21a8c5708afd15562a542ed8090807f003401f806d82ca17f201fc00d007e1e1c5658bcb157d00fe0068581001e1f1c00d84331ae2197401f806d15da2c1c2ed8ce30bf229bc0629191278248f4203881b031a121c318406d807e003400d806181c64d1c27b8e6a807f160400787c71ae21974219800d0eee209c00d8875007e27645768b0716222adc2ed86a10d4a0e9c2fb85f916ee12fc062919106d606540fe88630de62954948847503ae48f41e88a6e807f160400787c71ae21974006801b0d461adc35c89c115c22bf455585db0dba1194011c28302c2215a006c00f0b02006c0068061029e008c01f80cb00da107201fc14f0f8e1d7c6d588fb14661c344f39215044a132c15685550d1a056c4458139066e00fc676406d80361604007800d00c2053c01181570f8e2b2c55d8abf151a539c09390f11576052c4d89355073a3e7c024822f09e61d741508283025228cc0f781fd224d018600d8581001e1f1c006806100465214065875f146636ac11288fb0e1a132c4f382ad02b604e434e8e85021e2ada011c7c701721d74733854f281a552485480a0801b008c3ab802300861604007800d029e0492006c02300861b0c006889480c3160400787c702ea003c2c087c701be018403693b117d101b696c840505520284445400d80461594006847d06721dc436180430bfa003c2c088270d3a1abc0368061083a1c0420683ef0912353c17c82bf10762f92030c7c701be4b648218138801b008c36180430b02003c03083990746003444a806d8d3a0562006c7c7001a5524346861680c3008c02186c3112a008c0218581001e01b420e81910aca1b0c00d848d0bfa17a43e3869d0d5a1abc0ac95490cba1a3403b82bd031e1a0413a81bd097e17dc294823a80471604007809d029e1ddc413801b10ea01cc4ec8aed160e2c4456587750046055c0898aa107da3d3c2068359019e192437988471d8d008e0398b0700362bb40078b110eea) (ReplayFast.packedGroup 6 0x1df40d3403580860034000801b006a01bc0ab80390ac6050c02a85db00c62bf49bc8aad1616197c2dc88ab227e3d84141806d8c222ed442b406380aa176c0314055954e380c02a4063a156017442b833915562ac432f887f04f901764298a1b07da42ac370803f90be02241ad40358002006c446800d0072211c01a936110ae055c9bc8339155626b455789970e6a46c4099403595ca2a9c0388ae2806312b41fc402b87ba12c2006c00110ba00340008563003612342ed85650bfa1d5c66d8467006200d401f806f0a4632140158516807f00340008563006200d420e86ef0bfa006c24685db0aca1d5c4588523190e15cc32f8d530dd500d600680010ac6006c24685db0aca1d5c66d8467086600fc18985230746185419280350b7a07f411f80e704cd00d600680010ac6006c24685db0aca1d5c66d846708660c4c30a803f0a464edc2b94031801a17f4000801b091a15943ab85e9032200c430a805d00de148c22086dd06f6463c1a28343006a0a943da813c80bb00042b1800d0e1202dc0188615032217f400d848d0cbe176c2b287570bd200fc29184410c8612dc42b8035868a0d0c15286fd041604f2018c00d0eae00340c886dd0002158c00d848d0bb6159466d84670e9600340008563003612342fe865f0bb610cc5c393c0803f29e49c4808114850036000885d0002158c01885db001a007c3e68035175a017432f85f7095a23a429a8c6e80bb2aac55f83a7068202ba01ac0010ac600c42ed800d003e1f341a683e1086635c48ec821702aa16f432e881f002608842fc87930aa6152405380c50a6a01dc274816f023a036447e890d214d00c600d8001001a007c0378aa7074e2b9c0db8ae11372158c446884719fa423c34f8bb109e61da46f294d10c4e0bb455d8a7908660c945e285bc80472bfc55583a9157d007e01880630002158c02e85db0046003437785f7003e209c34f8cfd1d1a3c5c810807b10e1007e2ed85f7175a00d45578ab11546265c3728ef3003e46c481082770dd900d62dc8bad006a2b0c67e8769015100d65d685db1de60d04562873b006900c6031805d00460004018856280c700042b1805d0bb6270457f8aab10da00d4458847280bb008c0008563111a006c020cae515c20104553404595ca26e457381b7010222ac5b380c1017a1a940524041874e26e44238cd10d3e0cb467e908f011e304c369863f0212163c29e841905ce0c1415085bb244a319c1488913062e0b4c207814c804700042b188b10046176c32f866b0cce27045808aff155633442398e5f299e03043728ef3037a46741a0892308324c5201ac6e50311008e00680011162006c2b1834d13722b945708ae7154e199433083a7036e1fc49db80c1006a29e40cb81f5159a24041308a5f03ae0372006c0430002003403785630036008c02289c515fa2c2c5718aad0e922b042ed865f074e0d049788857008217dc2dc88ab00c501160118001001a0d3400d806d008a00042b185db00ba2eb42fb85f9096e01cc55185a9132e338c8d88fb9147d01ce00085630bb601bc02e85b90eee021445586dd00e502161948ac480e7176c2fb84b70bf22eb450d8857068205844888965145a1b0202ec5db00b901b60118001001a158c00d80450bb6197c02ecaab06522afa022c06f069a158c4dc8ae115ce2a9c55d83a706820112011c001001a01bc1a685630036008c57e8b0b15c60174556406390a6126c1b6405d8cbe176c2fb92f1093e13fc34f9165011e4084024889e80470174000800d00de158c2ed8063069a008c50d8bad0bee17e42dc84b7018a46440fe80d100da2ac44cb88ab23623ee436e8d2f0e5101b606885db0bee17e45d68a1b16ee218c37885db0d3e459467e8e8d011e2ecc7dc876901b24cd4481882902ed008e02e8001001a01bc2b185db00c627045808aab0e8e21b436e80e91766008a031c05d001a000403785630cba197c33586671ae227045808aab0f3a1d1c2ed886d17521d8432b883900da024c031406d874e114470f885314190176000800d111a006c553805d108e01bc1c28aa7074e2b9c57089b90ac61a7c1968cf1211e0424701809f082d017600d8001001a2b84446865d108e35c43ce84332266006c000806f070a158c34f8cdb14be03ac8c881fd0fc50036000885d0019007e32f88ab069201741a385390a7a1c5c1728753003d010e42e8000801b0004458800c807f22c4000400d8002158c00d800d15fa2b8c5848aad0bb600fc1d48ac0807f158c32f80318bb617e406284332322005e10c807c801f16dc185400d803600042b1834d001a1d1c00785db175a005c1f085a9010e197c4558031155e196c4f885b90682022c88b9131054100c63a385db0cbe17dc25b88ab0f3e446c1a482e5003d005e00d80010ac60d340068747001e2eb450d85db002e2bfc557865b15864bc42dc865f086603142fb88ab232212dc03e81450c8a15044b4896504ae058488b9130802f006c0008563069a00343a3800f175a176c6a6879f18fe005c0438aa309fa1bd400fc34f0b720a0a00bc01b0002158c1a6800d001e176c63f84b71a9a07f436f8a1b2322031497885f915561974335919d104a35c4230801f14f9003e00d80010ac60d3400689b915ca2b8455386df1a9a31fc27e83a703fa003c0c98aba801f12b400d801715c2)) (q (ReplayFast.packedGroup 6 0x2c600092a8815f00040c240ab80022d7a054c00104c50296000827081430004664409f80024db204ec00127c9026e000862e813300048d64095800241ea034c00100d1024e00089d48123000458b405b8002016a047c0011569022e000851e811300042f74087800229b2042c00115d502060008b1c80ff0004582407b80022c92038c00115b501b60008b0e80af0004543401f80022b2200cc7bd179100160008005161e006400f856315fa198c51c4047a11e30f47678c12803f001400c8b1124de35e200cc001000a2c3c00c806f0b5e007a016c001161e379c57e401d9122345443c4019800200145878a9715fa30d40008005161e4f3457e8b11104e2a5c4e293570032314443d8d7b195a007433b8047167e1e7445782cf0fde2b04556929106be3e2439f805f2a5e031404d401d80022c445878e011c4627146b28b0903f216bc4488893002a4104357815f21f5002e214887b059e2d92002c0010bde001403787350072158c00585ed185a01b42d78de707e62bfa002c0010af6000400585ed0e6a30b400e8b2515422c1c02b8e232432314438c8acb0cba198c02f80050caa155c2aa802d0026070c0e28a1703b500b60008b2500ae2b2c211886f055e2adc20484471431007600087350dba007454f8a952b324a2ca798be2803b000439a90ad0dba1b5c413801d160a4a2c1508071197617942f3802d05cd0076413807b085621f402e820d003901ee39a86dd2b322f8c22c879a80f31a143e4810680e715540a040718dba215c855833f00022c944ea85c119820f5a036c6dd0ac6178c022405d8e6a42b48ab86dd2b320174683845924da018e4e580e080bb1cd436e86d7215a2f8c03f84271276567443e402d80021b7439a89d5067a081c01683ed06ae2e8c37f817f0585016652789db037901560de841912461382022c001008900ce3db9216803b06040c1835e80170074005852308fa06440008b490a3d002e000801d00162a445718aeb16922b9a005c001003a002c4e28b0f152e2c2c9e683b301a221f433d86690cfa158c5cf85a3114e49bc9218a470bc207bc36b8bf30066249437490bf0491002e00e80d10016158c01c83b322f600042b185db163a04d402e400b8002034480983b3185a002c5a490af00b22c7a005c00101a2404c1d98c2d27da2c745928d4f001602ea01fd20d0ac50076000801d0bfa147c23e918b091900760ab8001007e2bac5708ae3152226e400e806f15da42bc90c8e2303de4a2c3cd84570b623034150403f8002018c01f95dd161d00fe0008063007e158c03785db0be63484022c7a310ad00fe031806d215e0154849803f0e6a0112036c00113aa2c945829243251606ba02ac85310aa1cd402a403f90a21b8c37081a9007d018e0008039153e26a454a8a971542328c3398c3f0f7a21f47ad84271069015647b8857215e129402a405f82ba38ac06f40598dba455c36b85fe808b23dc85784a5047206f41e48062806b1bfc96282cf016100c66608b84803b000400e401fa79a21ea00ecaeb08460f6200dc01f154d00365558d2714c5002e3cf88230039000600088b10002217400580010ac6006c246800d00721594022865f00b200d420e840d006100d602c80010ac6006c005848d0aca011432f805f006300042b1801b001612342ed8035001a00e42fb80311a15017e01a8001001a00e400580590f9a1ce420f83e10eee158c00d848d0bb6159419c8771008a197c7a785230bd21bbc43a85f70bf212b41aa829b00be145c25c84af03de08144c0885f12661ba412281f3053a01e4432892680bf00d43e6870d001a00042b1801b0eca06b40e688730af21f948b7863080b3002c000800d0072158c00d848d0aca1dc40228523006a1bbc19c865f0ae6017c1ac80cf016e17a402c85b91156342c5ac82c104061144095815280bf107c02cc5db0cbe17dc32f85db0bf217a43ab8d53009205ca022c5fd00170004458800a80871d04566400b80860004006803900be0ecc03680350ac6011437790930bb6197c2fb92f1019e16e40a5805911561cec005885680b3016455840458002217400d800d000200e41d9806d00be158c553913f008a0d645a5808f0d3e2ec48b28fb901e5011601a801b0002158c00680390dde01b41d9805f212644fc0228ae515ce102c20f8ff70cba1a7c0524045836e2b9c3bb8ef31e2a1fc49db85eb008a03046f0866101a9017e006800100720ecc0368563111a214c19c833b067a01c40a592f1175a0d4442e85b90cbe2ac4455805f0e7653da038c001001a00e419c801b2b3501b6000885d001a000401c83b30ac6006c4e08ae108e62c0455585db0672215c7798aff026244fc038886d00d901c600085630bb600d40068039181e033c0fe8dad0bf501b60008563001a00e419c86110bb60ecc77980350dde21d40368917050601c45c18b6503b2231c0824071922200d4000800d0072158c205840d083e3fdc0a681f50cba14dc32240678d4a0acc36a405f876a254487e40598672176c02f8856806b000445880010036158c0068039006a06442fe852301a22174246865f0aca1dc424685db06723d3c07486dd0bd2019c02c87db026a3d842fb840d0b861df42218923048a0a740f9400b8dce1ba4173800b10ca257c7a4873709850176098805d2156018e42b8055867e) (ReplayFast.packedGroup 6 0x467425b8343061a0b9c48f85bb18ce04b2033c3d70d890186359934680a72bb40018ae48083079c0a1403780a602643bb8b0b15062ac419987bd0f7601ac5fb86dd047e2634395859d09e6204401b82f305fe44f40fa403596161ef441a40218e760082017c06719bd008e3428689027a045c03b40178112016c2b180170bc601fc34f80f9005e015c037885d011e024404987430dca08fc62981a500e2201440380230e560cb4141804509e600da015c0930e8601143728c1f047e33cc1a2872b100a018200bc05b00de21742b1888d104e047400b808318622274020401781f2008c017805b10ba158c5bf8017138229f40da8ad0802f016c2b1801500de198c43e840b002e052a005c00b00690016015800482a3002c166414f853e00120a6c4e90009052e6458004828f099400240dd801603720a2c52f0009050e005876c8283094c002413f8d7e001209ecd67000904ee3158004827347840024137a3c6001209ac00b11dd04ce614800481e303c4002413186d20012097c00b042904b6005821082570dbc002412986d60012092c42f000904662188004822f08a4002411384420012087c2270009042e1e2800481f3016c037885d0ac603e4049806d0122023c05d807f0bc6215c668834519fa0cb4083c73513f103e6002805b00de16bc2b180f501f2474c43c887b0cc6102c57e9237191503e60028dd902a103d62d78118805f00bc00240ef8e8629e2072c74314f90166334866d137229e4571899b297e016206fd3611612109405ac6d70ce902a68e980a1015216bc6518bd2815300540398094814330b453c8ae315c24a2ca5f899b243202a45f14073800a017c0394095802a017c04a84070612100c2238be908f6224c0a081c10fde0282009c01500be21bc04a8012815316c46bd40a18aae1e3c05a871080e70ac436491e10f921eba009c01500be100c223846b112a004c34e8072812b001400a840b23c221f444087c90cba041a029c0951399005600a805b00a6217412a4053802a037c002805300b6158c00a822711da039405480850c7602842ed80c517350396002805311da089c00f80e5000a016c2b18669002a0e6443e840b05be0dc2072d3a90029037e02d885d1661014e00f80150152014c40988770f620054054805b0d32158a029c015003e014c05440d5800a49fc43d40c1877e035205ac0e5000902c604783ad010d02a61d3808e812f2a241e08a6e806317640184095978e12ca041c669021d019e0f7928480c72f54002404f827e03d200ac0150111008e00280ef012d007e42e805a802b007c00a805b10ba025200fc01500fe016c011801f0ebe021c2b1803922ca023a022cd770109007e00a80230196021c12d807f00b601bc04888270ac601b439a80b50316217400f8093011e037c60f818f00c500be113875f165a34fa011c01500b6158c070800500fe1dac1e6804f0906021200ac05b00de00bc00a805b0ac6008c3318bd10105005600a873100a600e402d85630e8629f43c08a74805f0054029805b00de158c02280230cc6379c3ce802f17a203e2017c00504c24ccc0174045800a1cc405894d3013d00be3a1806714e9005602d806f005e016c2b180a91856005434c8bd10826198c337804515fe231418a8bb104e900565618abf0d320054372817a8153298c33180a880cf45ac085402f800a030408e805300b601bc2b1885d00ce23b4011802f28c5042e3c08ae081830014029826100b601bc2b180b1213a198c5e18de70bc61a7c84780c11b623bcc31f83790ef24e3a058c0050eba0f1c4f38e7323be0e6c20580b11fba2f0c4698ae0820b227452f40238bc6008a076c10514cd020e5518117157d019e02d806f104e158c0418067175a2272033c9b915ca2a9c5708acd0682413403340839362227455d405380b601bc02d85630b5e21e43318233157d0116226921e8073020c0024025ab722b82010c7431505002e1a68005800a04942b1808b0072314433185fc800b04a43b881250072158c002800b0126021404785db067244fc5d8837f01da0a0a002c1290ee2001409280390ac6014c00580930102023c19c80450bc6044c46c810b00e208c402b400b8016049401c842302521dc400286ef0ac61cec019887d0cc619bc8a98b47004a07bc0fa8127122a0084308835702560c943e5849103464ae40ec412b83321492005c1250072014c0948ab1067227342118771000a1bbc2b1887d194e19b45a3800b0f5a22ba094c85d0249049e0e48b4302fa07ba092c0530b01030e34e80c28243269c08841199bce21e43348ae0821708fc0d288570ff6042c1c041138756406a012c025004e302c4d640ff848a37841c080ff10c9019e60f831100cd014e02d803900de158c022885d0d960ce4628866300a501162b180910bc61b94022410f8cc62b82086cfdd17862b82084c7e71c6201da082c69f04a103e63a08ab8818721e43c1865d0d9d027e3a1874114ed01a6462921703790126700809f018601a461b901919ce2244024871d02d9019e6f3866300ce27f2079c06f01110006000859481d700043f640e380021dca070c0010cf1037e000937a81b700042d640a38002028a06cc0011ad5035e0008a0a81ab000428040cf8002502a065c0010d25030e00094248183000442140bb8002348205cc00127d9))) (q (q (ReplayFast.packedGroup 6 0x1b48568048800f000c03680070b02158c36e8081002e021c049885d0bc61e9c047885701d20d0c1a28066800f000c0038091002e021c00483bf00162174047800300da005c04380930bc6040c3d983430d8a0d143d381068017000c03d809d22450026001800701760244036801507c2158c03d809d1776224499a90ad01461b5c36381b102cd001e003800300de01ec03686dd215a1b5c527896b00de001c413807b002e01fc35180db09fe0382003c01500ee0022001c0070ac6000c00580130b5e4d8442e8e5910f2102c334801b027607f437e81488027002c00385630006005c3bb8013072a30b400c887910f6379c336866f0cd22b9c52f8ae314f210944858d2d1b1a559c0f781f5019a141c15089010396037200cc02909a9004e00a80070006005c009887b081600640fe923d216e10045d18aad088e299453f823f02c5006642e813a8027000c00b8395185a002c00385630026299453f8b0b259a411c01987a7176242f487d81f52a5608f448e812f17b1004e0018007002e0e540058563111a1ec442e80368017001c2b1806f0b5e21e4041800700de16bc001801710ba3a7c43d840b185a158c43c866f0cda4d8421283dd027607bc06a812903fa299453f8b09155a03144ce8733074a0a82003c00b0b5e000c0098007006a21e2003c01300164d842d78003002e00541f085ed003a21e443d86fd0cda19bc205842503fa009c0fa812b0df625640628031151229bc58c8201266211e402a90c7000e02cc6b684c08027002c9b085af0006005c009839510f221ec2128183185a00645768a8914de0e7c58c88470cf64cc42fa8bb303de266415040198026002c2d78879014a0e4400c8c8d004900660018c2d0b5e21ec212887926c2029405a80a08027005400593610b5e000c00b83e10bda21e443d865d030630b421280130df61bf406a9235095a0f740fa8205027e0dcc4ac80c109fe08042608007026a1262009d3610b5e2c445848d03018632d2005c5810eee000c00b800b0026178c00c80291372297c5718a7922ae00d44784019802e000c5768a891622276453780970cd2335c66386dd097e12dc06980c908c21bf44ce89cf1762006415040138006005c1ca8c2d0016004c5768a89162229bc58380d726be331c92d86dd045e55048cf915d096e02b421f403580b2116a009c00b0006004c054400b802a000c00580088063324c5f1400b800630b400a800b10f221f4205828f16222d8c583400b8cc619bc57e8a7d160e310c4cd8be2801301e402f8139080e100c91e813b071204c2001c00b0006002407a85628013000c2b18777001200a62ed8669002a0f8443e85f7084e1094014850b10f215c4032821f12d2244c853849702410026005800300de158c12d80171372297c57384d515c6380c1df80331a322d5c337959903de050c0f380ff2b35000e005825b001216bc9b08031104e014c0018e5910f22d5c21384250cf6050c0f38b9d10ad00c600493610b5e002c12d801710f630b40fc8061030619a433d842500ca25a401880df006a1bec25b86fd057614fc0f281428063211c0188b10806b00242d7800b10f6096c616806103f219ec02e80de80631bf402088568013002c00480af007602bc92d85d9185a21e443e919503760b446218bdf0bc200c48328034807719cc0554009802e002c616877704b600544138061001201cc0358095160e11744238b1114de035c55b81d723f616dc27f90df03521112004c017185a00541f085e30cd2142c7ee810524b610942fb8879019215c414488af00ca087c00489e5223e25a448981110b3600ea035c25b0016005c616882700c2004c4238b1114de035c583935f0bf2317486f81a916ee0c2c3718bb30355018600b8a5f15da0184571403b8a82047a005c03b0ac6002c12d801701ee4d8442e88790cda19bc43d806b14ca2c243d38bb1084a43ec60f8aac81ef00ec2b1800b04b6005c03788790cda19bc07b8a6516161e9c82388cb176243ea07bc6dd0ac621e4035c66f0cda1bf4acc8115028500ee005825b007601ac616887926c22f4c33b80f7018321e443d81830bda005cacc81510dfa33fc0fa8143096a256400484ff098101ae01d800b02164d8406a889880771604005825b002e209c03b806b04aa21e4336866f185a21ec01d842516222adc0fa86dd0bc6247408d406b80ee002c085806b10f607f4205813080d72e8c016400396162c440018b08803b4d845888b091a060072005c01700161edc3dc87b114ca271403585630bc61e9c5d8827310ba2ab417581030e4213cc3d98343068a1ca41eb831d217901ae3d893ea801716bc3bb8017001622342b1806f14d2273458587bd0dba178c42b8bb10f4e0efc035898d06c22174558810306860d141c186c480c30efc02e400b8182005c00582730f761b741df89a102f6298a005c0c104b6005c616800b00762adc5378d270206178c35886b50f66187c1a183450ded00ee02e8060801703041b98c2d0b5e00543bb85ed04b6005c1f0803b162229bc2f187bd0f761b740358bb10f4e215c4c680fd06c249b400c81f500160a844ac84c109de0bf201dc25b00ba178c359803b15f903062d7825b002e01dc58591950182273402e4077802a005c0a0807900be04e403b840301e21a24ab540898dba242c5d18d2d10ae) (ReplayFast.packedGroup 5 0x5402d806f0016002400b810f00061cc4008800f0256528c20187e51032173c00c88790f3a36ac427832f09bd00660418562802717e406289ef029900460218002801f000c3988015024a046408440078016000c0068007030e01340104007801a002c0018731002e00540048395013e135c0728c2b001e001c331869f19c603b2007c0f10fce0512006c00b00061cc400b8015028e0464078814d0072008480a809e8017002c001873500d9002e00180d100b6158c03785af00061cd40164003801a000c0408017010e002c1df805b0ac602142ed8093139e2ec442e808f0206454439087b309e646741a180bd05ce21943934003801a002c042805b0ac6000c00b801510ba00443f380eb0232003a008c017001a021c005808500b601bc42e80b1011e02442b180450686000c03f80130cbe3ccc256802b029e015a005c00d003a002c06c805b10ba023c00b80870126158c00185e3020606946a28057009a01c2005c003002a0074004800b02721364006805b10ba023c02b801700a2021c2b185e30206291430f807109ca1d74659400d802e005402d801910ba09540068563000630ac00d814d018a528c285840314be2a9c57287e5183e276c009858b04ea004200dc00d0816016c08685628033003400a805b0ac6000c00b806f003e095400c814d018a528c20184470fca162c618850b14be2a9c573870513b6004c01990ff048e0d7200cc05b00de005c00f8255000600342b18015081604e47ee887d10f6157c3e789b914be2a9c573866f0f7207d40938019021e018c3898acd281a133c009852723ca029a006c05b003a217400b802304aa158c0278c2b13b6411c019821f1226006c006869f140a2bfa011c01500060024011800b802a000c02d885d002e0f740058563029a04ec0788113004a01f41a580be804b158c2008403056a02fc04681688047000c00a840b027221f426c89e70cba04fa00ec0f300b5003602d8563002e4c14006401b802e00541f08a630cc6011a008c069118a004200cca79154e005c52f89911486378439686e705ca03ec3904013802e072c22983a50916102c007c0c50299002e03a8117026d0026087875f02661c543f380f10279001e011860e8007005c0018087077e000c00380850016020400485630bb601b4049800f0122217404c808f007a0222007c0f30011002e00b8003010e001c042800900de217405885630bb6023c0488cd1017601b403f80cb01d6197c080800f1e6500260018017010e01b40038085077e0024040807b0126038c05c86dd18022fec36b80cf0096031c0e880d30c32048a004c827000601ec003808500fe)) (q (ReplayFast.packedGroup 3 0x140018001001a1234031879d001f00fc02d400d8012000c000801d001a1854026862c801b000c0058573003e4edc2b240018016002400280030136158c0c887b10001002e00480030a450026002800300b6158c2fe866300de02dc43c4007800617a2002c08b0007000c00a800b00b6158c002873b0e861d04040805700e20024042800f0cbe01fa002c01500b6158c0018017001a0084037885d000e03bc4f78004801b016c2b1800b0006043c008800d036e176c3348fdd08160062006c003030e002c006804c8023016c2b180110cd2176c005801710ba004a007c05b0ac6176c005810f001e00665c3812a8023) (q (ReplayFast.packedGroup 2 0x240058003000e145c39e8001003e15943ce80110c2a0e8c1bb8325047e2f143874011800a000c000879d001a12340878713095a016c91f8562800f000c00284ff001a1234008805b0ac619a443c800300161854073801f0746016c0018007001600143db87b90ac6007c2b285fd0eae45946bd802e8023) (ReplayFast.packedGroup 0 0x1800500020034007848c8003))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466176 : (runProg 6 (evenMask 217) (s2466176,get4 s2466176 0) p2466176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h58 h59 h61 h112 h122 h123 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466176 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2815,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3965,Z849,Z849⟩,(R (R Z1476 u89 89) u125 125),Z2156⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4043,Z998,Z998⟩,(R u32 Z1593 32),Z2353⟩,⟨⟨(R u43 Z481 43),Z3415,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1139 71),(R Z4143 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3811,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1947 70),Z2712⟩⟩,⟨⟨⟨Z35,(R Z2853 u115 115),Z35,Z35⟩,⟨Z880,Z3983,Z880,Z880⟩,(R u32 Z1493 32),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3245 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨Z538,Z3496,Z538,Z538⟩,⟨Z1176,Z4165,Z1176,Z1176⟩,Z1840,(R u51 Z2610 51)⟩,⟨⟨(R u7 Z691 7),Z3903,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1379,(R u71 Z1988 71),Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z2893 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4005,Z909,Z909⟩,(R Z1530 u96 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1715,Z2422⟩,⟨⟨Z578,Z3559,Z578,Z578⟩,(R u57 Z1229 57),(R Z1875 u5 5),(R u51 Z2655 51)⟩,⟨⟨(R u71 Z729 71),(R Z3923 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,Z2022,Z2777⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z4023,Z958,Z958⟩,Z1549,Z2331⟩,⟨⟨Z450,Z3357,Z450,Z450⟩,⟨(R u70 Z1099 70),(R Z4115 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,Z1306,(R u6 Z1909 6),Z2687⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1428,(R u43 Z2075 43),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3971,Z856,Z856⟩,(R (R Z1480 u89 89) u125 125),(R Z2165 u105 105)⟩,⟨⟨(R u71 Z309 71),(R u128 Z3200 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2362⟩,⟨⟨(R u43 Z490 43),Z3425,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1820 u44 44) u164 164),Z2583⟩,⟨⟨(R u70 Z664 70),Z3821,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 Z1355 123),Z1952,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3987,Z889,Z889⟩,Z1499,Z2269⟩,⟨⟨(R u1 Z370 1),(R u123 Z3255 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4068,Z1039,Z1039⟩,(R u65 Z1679 65),(R u43 Z2388 43)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3505,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1190,Z1846,(R (R u51 Z2617 51) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1383,(R u71 Z1997 71),Z2759⟩⟩,⟨⟨⟨Z162,(R u128 Z2903 128),Z162,Z162⟩,⟨Z919,Z4009,Z919,Z919⟩,(R u32 Z1535 32),Z2304⟩,⟨⟨Z425,Z3321,Z425,Z425⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1721,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,(R u57 Z1235 57),Z1881,Z2659⟩,⟨⟨Z739,Z3929,Z739,Z739⟩,Z1405,Z2033,Z2782⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3086 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),Z4028,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1571,Z2335⟩,⟨⟨Z457,Z3375,Z457,Z457⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R u51 Z1749 51),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1918 6),Z2691⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1440,(R u57 Z2081 57),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3975,Z866,Z866⟩,(R u32 Z1484 32),(R Z2169 u122 122)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1008,Z4052,Z1008,Z1008⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2374⟩,⟨⟨Z503,Z3445,Z503,Z503⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1825 u44 44) u164 164),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u123 Z1366 123),(R u7 Z1967 7),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2880 u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3993,Z896,Z896⟩,Z1513,Z2276⟩,⟨⟨(R u1 Z379 1),(R u128 Z3292 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4073,Z1048,Z1048⟩,Z1696,(R u43 Z2393 43)⟩,⟨⟨Z568,Z3522,Z568,Z568⟩,(R Z1210 u96 96),Z1850,Z2647⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1387 32),(R u71 Z2003 71),Z2764⟩⟩,⟨⟨⟨Z188,(R u57 Z2926 57),Z188,Z188⟩,⟨Z935,Z4013,Z935,Z935⟩,(R u32 Z1539 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z433,Z3325,Z433,Z433⟩,⟨(R u6 Z1077 6),(R Z4105 u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2450⟩,⟨⟨(R Z604 u5 5),Z3611,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1275,Z1889,Z2663⟩,⟨⟨(R u32 Z751 32),Z3933,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1415,Z2049,Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3096 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4032,Z981,Z981⟩,Z1576,Z2340⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u51 Z1758 51),Z2547⟩,⟨⟨(R u6 Z635 6),Z3692,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u6 Z1924 6),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1451 u61 61) u157 157),Z2124,(R u51 Z2807 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3979,Z873,Z873⟩,Z1488,(R u43 Z2188 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z4058,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),(R Z2379 u112 112)⟩,⟨⟨(R Z525 u107 107),Z3488,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u32 Z1168 32),Z4161,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1836,(R u51 Z2601 51)⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R u7 Z1974 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z902 51),(R Z3999 u112 112),(R u51 Z902 51),(R u51 Z902 51)⟩,Z1525,Z2283⟩,⟨⟨(R u1 Z386 1),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4078,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1704,Z2398⟩,⟨⟨Z574,Z3547,Z574,Z574⟩,(R u57 Z1220 57),Z1860,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z721 71),Z3917,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1391,Z2013,Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 (R u121 Z3026 121) 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u115 115),Z4017,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u32 Z1544 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z442,Z3351,Z442,Z442⟩,⟨(R u70 Z1091 70),Z4110,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,(R (R Z1292 u58 58) u154 154),(R Z1900 u69 69),Z2667⟩,⟨⟨Z761,Z3937,Z761,Z761⟩,(R Z1423 u96 96),(R u57 (R u43 Z2067 43) 57),Z2791⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4037,Z992,Z992⟩,(R Z1584 u96 96),Z2345⟩,⟨⟨Z474,Z3388,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4138,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1796 u107 107) u115 115),Z2560⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1336,(R u70 Z1940 70),Z2703⟩,⟨⟨(R u65 Z830 65),Z3961,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u51 Z2811 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u51 Z2817 51),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z850,Z3966,Z850,Z850⟩,(R (R Z1477 u89 89) u125 125),Z2158⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z4044,Z999,Z999⟩,(R u32 Z1595 32),Z2354⟩,⟨⟨(R u43 Z484 43),Z3417,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1142 71),(R Z4144 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1949 70),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2854 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3984,Z882,Z882⟩,(R u32 Z1494 32),Z2263⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3246 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,(R Z1661 u161 161),Z2385⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3498,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u32 Z1178 32),Z4166,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1841,(R u51 Z2613 51)⟩,⟨⟨(R u7 Z694 7),Z3904,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1380 32),(R u71 Z1991 71),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z2896 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z911 51),Z4006,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1531 u96 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3318,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1716,Z2424⟩,⟨⟨Z579,Z3560,Z579,Z579⟩,(R u57 Z1231 57),(R Z1876 u5 5),(R u51 Z2656 51)⟩,⟨⟨(R u71 Z730 71),(R Z3924 u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1399,Z2023,Z2778⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R u123 Z3083 123) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,(R Z4024 u112 112),Z963,Z963⟩,Z1550,Z2332⟩,⟨⟨Z451,Z3359,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,Z1307,(R u6 Z1912 6),Z2688⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1429,(R u57 (R u43 Z2076 43) 57),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3972,Z858,Z858⟩,Z1481,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R (R Z3209 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4048,Z1003,Z1003⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2363⟩,⟨⟨(R u43 Z493 43),Z3427,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1821 u44 44) u164 164),Z2586⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 Z1357 123),Z1958,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3988,Z892,Z892⟩,Z1500,(R (R Z2270 u107 107) u112 112)⟩,⟨⟨(R u1 Z373 1),(R u123 Z3256 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,(R Z4069 u112 112),Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),(R u43 Z2389 43)⟩,⟨⟨Z557,Z3517,Z557,Z557⟩,Z1193,Z1847,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1384,(R u71 Z1999 71),Z2760⟩⟩,⟨⟨⟨Z163,Z2904,Z163,Z163⟩,⟨Z925,Z4010,Z925,Z925⟩,(R u32 Z1536 32),Z2306⟩,⟨⟨Z427,Z3322,Z427,Z427⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,Z2437⟩,⟨⟨Z599,Z3603,Z599,Z599⟩,Z1237,Z1883,Z2660⟩,⟨⟨(R u32 Z745 32),Z3930,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1409,Z2034,Z2783⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3087 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),Z4029,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1572,Z2336⟩,⟨⟨Z459,Z3376,Z459,Z459⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R u43 Z1751 43),(R u57 Z2505 57)⟩,⟨⟨(R Z630 u69 69),Z3689,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1920 6),Z2692⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1445,(R u57 Z2083 57),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2834,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3976,Z868,Z868⟩,(R u32 Z1485 32),(R u43 Z2181 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z4054,Z1013,Z1013⟩,Z1640,(R Z2376 u112 112)⟩,⟨⟨Z512,Z3446,Z512,Z512⟩,⟨Z1158,Z4158,Z1158,Z1158⟩,Z1828,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u123 Z1367 123),(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,(R (R Z2881 u64 64) u184 184),Z88,Z88⟩,⟨Z897,Z3994,Z897,Z897⟩,Z1514,Z2278⟩,⟨⟨(R u1 Z382 1),(R u128 Z3295 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4074,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,(R u43 Z2394 43)⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,(R Z1213 u96 96),Z1851,(R u51 Z2648 51)⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1388 32),(R u71 Z2004 71),Z2765⟩⟩,⟨⟨⟨Z189,(R u57 Z2927 57),Z189,Z189⟩,⟨(R Z947 u115 115),Z4014,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u32 Z1540 32),(R Z2324 u105 105)⟩,⟨⟨Z434,Z3326,Z434,Z434⟩,⟨(R Z1079 u150 150),Z4106,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1730,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,Z1277,Z1890,Z2664⟩,⟨⟨Z752,Z3934,Z752,Z752⟩,Z1416,(R Z2059 u112 112),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3097 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z4033,Z985,Z985⟩,(R Z1581 u96 96),Z2341⟩,⟨⟨Z468,Z3384,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4135,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u51 (R u43 Z1760 43) 51),Z2548⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1322,(R u6 Z1925 6),(R Z2697 u115 115)⟩,⟨⟨(R Z814 u145 145),Z3956,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1452 u61 61) u157 157),Z2126,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3980,Z875,Z875⟩,Z1490,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 (R u123 Z3242 123) 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z4059,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),(R Z2381 u112 112)⟩,⟨⟨(R Z526 u107 107),Z3489,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,Z1837,(R u51 Z2604 51)⟩,⟨⟨Z682,Z3900,Z682,Z682⟩,(R u32 Z1376 32),(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z2887 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,(R Z4000 u112 112),Z903,Z903⟩,Z1526,Z2287⟩,⟨⟨(R Z391 u137 137),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1056 u69 69),Z4079,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,(R u43 Z2399 43)⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,(R u57 Z1223 57),Z1866,(R u51 Z2652 51)⟩,⟨⟨(R u71 Z723 71),Z3918,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1392 32),Z2014,Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 (R u121 Z3029 121) 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4018,Z951,Z951⟩,Z1545,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z443,Z3352,Z443,Z443⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3637,Z613,Z613⟩,(R (R Z1293 u58 58) u154 154),(R Z1901 u69 69),Z2684⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3938,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1424 u96 96),(R u57 Z2070 57),Z2792⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z4039,Z995,Z995⟩,(R Z1585 u96 96),Z2346⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1797 u107 107) u115 115),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1339,(R u70 Z1941 70),Z2704⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3962,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1457,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u51 Z2812 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u51 Z2818 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z852,Z3969,Z852,Z852⟩,(R Z1478 u125 125),Z2161⟩,⟨⟨(R u71 Z303 71),(R u128 Z3198 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,(R u32 Z1599 32),Z2360⟩,⟨⟨Z486,Z3420,Z486,Z486⟩,⟨(R u71 Z1144 71),(R Z4145 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,Z2579⟩,⟨⟨(R Z656 u142 142),Z3817,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1353,(R u70 Z1950 70),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2857 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3985,Z884,Z884⟩,(R u32 Z1496 32),Z2264⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3247 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4065,Z1035,Z1035⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3500,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1181 32),Z4167,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1843,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3905,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1381 32),(R u71 Z1993 71),Z2757⟩⟩,⟨⟨⟨Z141,(R u128 Z2899 128),Z141,Z141⟩,⟨(R u51 Z913 51),Z4007,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1533 u96 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1718,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z580,Z3581,Z580,Z580⟩,(R u57 Z1232 57),Z1879,(R u51 Z2657 51)⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1403,Z2025,Z2780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R u123 Z3084 123) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z4025,Z964,Z964⟩,Z1552,Z2333⟩,⟨⟨Z453,Z3372,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z625,Z3665,Z625,Z625⟩,Z1312,(R u6 Z1914 6),Z2689⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1431,(R u57 (R u43 Z2078 43) 57),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u51 Z2823 51),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3973,Z860,Z860⟩,(R u32 Z1482 32),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2365⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1823 u44 44) u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u123 Z1358 123),(R u7 Z1962 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2869,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3991,Z894,Z894⟩,Z1506,(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u1 Z376 1),Z3257,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4070,Z1043,Z1043⟩,Z1693,Z2390⟩,⟨⟨Z560,Z3519,Z560,Z560⟩,Z1196,Z1848,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3909,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1385,(R u71 Z2000 71),Z2761⟩⟩,⟨⟨⟨Z164,(R u128 Z2905 128),Z164,Z164⟩,⟨Z926,Z4011,Z926,Z926⟩,(R u32 Z1537 32),Z2311⟩,⟨⟨Z428,Z3323,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4102,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2439⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1269,Z1884,Z2661⟩,⟨⟨Z746,Z3931,Z746,Z746⟩,Z1410,Z2035,Z2784⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3088 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),Z4030,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1573,Z2337⟩,⟨⟨Z460,Z3378,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u51 Z1752 51),(R u57 Z2506 57)⟩,⟨⟨(R Z631 u69 69),Z3690,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1921 6),Z2693⟩,⟨⟨(R u1 Z806 1),Z3950,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1449 u157 157),Z2117,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3977,Z870,Z870⟩,Z1486,(R u43 Z2183 43)⟩,⟨⟨Z315,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z315,Z315⟩,⟨Z1019,(R Z4055 u112 112),Z1019,Z1019⟩,(R u1 Z1644 1),(R Z2377 u112 112)⟩,⟨⟨(R Z522 u107 107),Z3470,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1829,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 Z1368 123),(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3997,Z898,Z898⟩,Z1516,Z2280⟩,⟨⟨(R u1 Z383 1),(R u128 Z3301 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4075,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,(R u43 Z2395 43)⟩,⟨⟨Z570,Z3545,Z570,Z570⟩,(R Z1214 u96 96),Z1852,(R u51 Z2649 51)⟩,⟨⟨(R u71 Z717 71),Z3915,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1389,Z2005,Z2766⟩⟩,⟨⟨⟨Z190,(R u57 Z2928 57),Z190,Z190⟩,⟨(R Z948 u115 115),Z4015,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u32 Z1541 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z437,Z3327,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,Z1286,Z1892,Z2665⟩,⟨⟨(R u32 Z755 32),Z3935,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1417,(R Z2061 u112 112),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4034,Z986,Z986⟩,(R Z1582 u96 96),Z2342⟩,⟨⟨Z469,Z3385,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4136,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u51 (R u43 Z1763 43) 51),Z2551⟩,⟨⟨(R u6 Z641 6),Z3742,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1328,(R u70 Z1935 70),(R Z2698 u115 115)⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1453 u61 61) u157 157),Z2135,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2846,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3981,Z876,Z876⟩,Z1491,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 (R u123 Z3243 123) 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1028 u5 5),Z4060,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,⟨(R u32 Z1172 32),Z4163,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1838,(R u51 Z2606 51)⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,Z1377,(R u7 Z1977 7),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z2890 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z905 51),Z4001,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1528 u96 96),Z2289⟩,⟨⟨(R u65 Z396 65),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,Z1707,(R u43 Z2401 43)⟩,⟨⟨Z576,Z3553,Z576,Z576⟩,(R u57 Z1225 57),Z1869,(R u51 Z2653 51)⟩,⟨⟨(R u71 Z726 71),Z3921,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1393 32),Z2016,Z2771⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 (R u121 Z3038 121) 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4020,Z952,Z952⟩,Z1546,Z2329⟩,⟨⟨Z446,Z3353,Z446,Z446⟩,⟨(R u70 Z1095 70),Z4112,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z616,Z3639,Z616,Z616⟩,(R (R Z1294 u58 58) u154 154),(R Z1903 u69 69),Z2685⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3940,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1426 u96 96),(R u57 Z2072 57),Z2793⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z996,(R Z4040 u112 112),Z996,Z996⟩,(R u32 Z1589 32),Z2348⟩,⟨⟨(R u43 Z478 43),Z3412,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1129 7),(R Z4140 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1798 u107 107) u115 115),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1944 70),Z2706⟩,⟨⟨Z845,(R Z3963 u112 112),Z845,Z845⟩,Z1462,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u51 Z2813 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u51 Z2819 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3970,Z854,Z854⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z308 71),(R u128 Z3199 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,(R u32 Z1601 32),Z2361⟩,⟨⟨(R u43 Z487 43),Z3422,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1148 71),(R Z4146 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,Z2580⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R u70 Z1951 70),(R Z2723 u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3986,Z886,Z886⟩,(R u32 Z1497 32),Z2265⟩,⟨⟨Z368,(R u123 Z3254 123),Z368,Z368⟩,⟨Z1037,Z4066,Z1037,Z1037⟩,(R u65 Z1673 65),(R u43 Z2387 43)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3501,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1186,Z1845,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3906,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1382 32),(R u71 Z1994 71),Z2758⟩⟩,⟨⟨⟨Z161,(R u128 Z2902 128),Z161,Z161⟩,⟨(R u51 Z916 51),Z4008,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1534,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z424,Z3320,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z590,Z3598,Z590,Z590⟩,(R u57 Z1234 57),Z1880,Z2658⟩,⟨⟨Z735,Z3926,Z735,Z735⟩,Z1404,Z2028,Z2781⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R u123 Z3085 123) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z4027,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1560,Z2334⟩,⟨⟨Z454,Z3373,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u43 Z1748 43),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z627 u69 69),Z3666,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1316 u89 89),(R u6 Z1915 6),Z2690⟩,⟨⟨(R u1 Z800 1),Z3946,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1434,(R u57 (R u43 Z2080 43) 57),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2824 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3974,Z863,Z863⟩,(R u32 Z1483 32),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1005,Z4051,Z1005,Z1005⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2372⟩,⟨⟨Z501,Z3443,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1824 u44 44) u164 164),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,(R u7 Z1965 7),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2875,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3992,Z895,Z895⟩,Z1512,(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R u1 Z377 1),(R u128 Z3291 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4072,Z1045,Z1045⟩,Z1695,Z2392⟩,⟨⟨Z567,Z3521,Z567,Z567⟩,Z1202,Z1849,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3910,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1386 32),(R u71 Z2002 71),Z2762⟩⟩,⟨⟨⟨Z187,Z2908,Z187,Z187⟩,⟨Z929,Z4012,Z929,Z929⟩,(R u32 Z1538 32),Z2317⟩,⟨⟨Z431,Z3324,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4104,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2444⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,Z1886,Z2662⟩,⟨⟨(R u32 Z749 32),Z3932,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1411,Z2043,Z2785⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z3095 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z4031,Z980,Z980⟩,Z1575,Z2339⟩,⟨⟨Z463,Z3380,Z463,Z463⟩,⟨(R u7 Z1116 7),(R Z4132 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u51 (R u43 Z1754 43) 51),Z2541⟩,⟨⟨Z633,Z3691,Z633,Z633⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1923 6),(R Z2694 u115 115)⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1450 u61 61) u157 157),Z2122,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2836,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3978,Z872,Z872⟩,Z1487,(R u43 Z2185 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z4056,Z1022,Z1022⟩,(R u1 Z1647 1),(R Z2378 u112 112)⟩,⟨⟨(R Z524 u107 107),Z3471,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u32 Z1165 32),Z4160,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1834,(R u51 Z2600 51)⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1369 u89 89),(R u7 Z1973 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3998,Z900,Z900⟩,Z1517,Z2281⟩,⟨⟨(R u1 Z385 1),(R u128 (R Z3312 u96 96) 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z4076,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,Z2396⟩,⟨⟨Z573,Z3546,Z573,Z573⟩,(R Z1215 u96 96),Z1854,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z720 71),Z3916,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1390,Z2011,Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u115 115),Z4016,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u32 Z1543 32),(R Z2326 u125 125)⟩,⟨⟨Z440,Z3328,Z440,Z440⟩,⟨(R u70 Z1089 70),Z4109,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,(R (R Z1291 u58 58) u154 154),Z1895,Z2666⟩,⟨⟨(R u32 Z758 32),Z3936,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1421,(R Z2063 u112 112),Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3178,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,Z4036,Z987,Z987⟩,(R Z1583 u96 96),Z2343⟩,⟨⟨Z472,Z3386,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4137,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2557⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1334,(R u70 Z1938 70),Z2700⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2847,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3982,Z878,Z878⟩,(R u32 Z1492 32),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R u123 Z3244 123) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4061,Z1031,Z1031⟩,(R u1 Z1655 1),(R u43 Z2383 43)⟩,⟨⟨Z532,Z3495,Z532,Z532⟩,⟨(R u32 Z1174 32),Z4164,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1839,(R u51 Z2607 51)⟩,⟨⟨(R u7 Z688 7),Z3902,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1378,(R u7 Z1978 7),Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2892,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z907 51),Z4002,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1529 u96 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),(R Z4082 u112 112),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2406⟩,⟨⟨Z577,Z3555,Z577,Z577⟩,(R u57 Z1226 57),(R Z1874 u5 5),(R u51 Z2654 51)⟩,⟨⟨(R u71 Z727 71),Z3922,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1394 32),Z2019,Z2776⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 (R (R Z3050 u107 107) u115 115) 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z4021,Z957,Z957⟩,Z1547,Z2330⟩,⟨⟨Z448,Z3355,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4114,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1743,(R u57 Z2493 57)⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,(R (R Z1295 u58 58) u154 154),Z1905,Z2686⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3941,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1427 u96 96),(R u57 Z2074 57),Z2794⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z997,Z4041,Z997,Z997⟩,(R u32 Z1590 32),Z2351⟩,⟨⟨Z480,Z3413,Z480,Z480⟩,⟨(R u7 Z1130 7),(R Z4142 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3810,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1946 70),Z2707⟩,⟨⟨Z847,(R Z3964 u112 112),Z847,Z847⟩,Z1468,Z2154,Z2814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466176 ok2466176)
